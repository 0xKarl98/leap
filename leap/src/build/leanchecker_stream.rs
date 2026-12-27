#![forbid(unsafe_code)]
//! Fast parallel zero-`Store` streaming `.olean` loader and flat-`Input` checker for `bin/leanchecker`.
//!
//! Decodes `.olean` parts in parallel across worker threads directly into compact per-module arenas
//! (checking `.olean`/`.olean.server`/`.olean.private` part consistency per module and dropping each
//! `Image` immediately), then streams modules in topological order straight into `leap_kernel::parse::Input`
//! without building a global `Store` or `ToKernel` hash-consing table.

use super::const_section::{ConstSection, DecodeMemo, MutStoreSink};
use super::deps::DependencySet;
use super::leanchecker::{
    ModuleLoader, STOCK_TOOLCHAIN, adjust_olean_level, kernel_threads, println_unless_silent,
};
use super::module_data::ModuleData as LeapModuleData;
use super::plan::Import as PlanImport;
use crate::artifact::Section as ArtifactSection;
use crate::env::{Const, Hints, Kind, Store};
use crate::expr::{E, Expr};
use crate::level::{LNode, Level};
use crate::name::{Name, Part};
use lean_rt::obj::Ref;
use lean_rt::verified::{Ctor, Image};
use lean_rt::view::{Array, List, Nat};
use lean_rt::views as lean;
use leap_kernel::declaration::{
    Constructor, Declaration, Inductive, InductiveBlock, QuotientKind, Safety, Signature,
};
use leap_kernel::env::{Hints as KHints, Kind as KKind};
use leap_kernel::parse::Input;
use leap_kernel::term::{self as kt, Node as KNode, Univ as KUniv};
use num_bigint::BigUint;
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::time::{Duration, Instant};

/// Compact per-module name representation (index 0 is always `Anon`).
#[derive(Clone, PartialEq, Eq, Hash)]
enum ModName {
    Anon,
    Str(u32, Box<str>),
    Num(u32, u64),
}

/// Compact per-module universe level (index 0 is always `Zero`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum ModLevel {
    Zero,
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

/// Compact per-module expression node: `MData` is unwrapped and binder names/infos/`nondep` are erased.
#[derive(Clone)]
enum ModExpr {
    BVar(u32),
    Sort(u32),
    Const(u32, u32, u32), // (mod_name, u32_pool start, len)
    App(u32, u32),
    Lam(u32, u32),
    Pi(u32, u32),
    Let(u32, u32, u32),
    Nat(u64),
    BigNat(Box<BigUint>),
    Str(Box<str>),
    Proj(u32, u32, u32), // (struct mod_name, field idx, inner mod_expr)
}

struct ModArena {
    names: Vec<ModName>,
    name_intern: FxHashMap<ModName, u32>,
    levels: Vec<ModLevel>,
    exprs: Vec<ModExpr>,
    u32_pool: Vec<u32>,
}

impl ModArena {
    fn new() -> Self {
        let mut name_intern = FxHashMap::default();
        name_intern.insert(ModName::Anon, 0);
        Self {
            names: vec![ModName::Anon],
            name_intern,
            levels: vec![ModLevel::Zero],
            exprs: Vec::new(),
            u32_pool: Vec::new(),
        }
    }

    fn intern_name(&mut self, n: ModName) -> u32 {
        if let Some(&id) = self.name_intern.get(&n) {
            return id;
        }
        let id = self.names.len() as u32;
        self.names.push(n.clone());
        self.name_intern.insert(n, id);
        id
    }

    fn push_level(&mut self, l: ModLevel) -> u32 {
        if matches!(l, ModLevel::Zero) {
            return 0;
        }
        let id = self.levels.len() as u32;
        self.levels.push(l);
        id
    }

    fn push_expr(&mut self, e: ModExpr) -> u32 {
        let id = self.exprs.len() as u32;
        self.exprs.push(e);
        id
    }

    fn push_u32_slice(&mut self, xs: &[u32]) -> (u32, u32) {
        let start = self.u32_pool.len() as u32;
        self.u32_pool.extend_from_slice(xs);
        (start, xs.len() as u32)
    }

    fn display_name(&self, mut id: u32) -> String {
        let mut parts: Vec<String> = Vec::new();
        while id != 0 {
            match &self.names[id as usize] {
                ModName::Anon => break,
                ModName::Str(pre, s) => {
                    parts.push(s.to_string());
                    id = *pre;
                }
                ModName::Num(pre, n) => {
                    parts.push(n.to_string());
                    id = *pre;
                }
            }
        }
        parts.reverse();
        if parts.is_empty() { "[anonymous]".into() } else { parts.join(".") }
    }
}

struct ModRecRule {
    ctor: u32,
    nfields: u32,
    rhs: u32,
}

enum ModKind {
    Axiom,
    Def { value: u32, hints: Hints, all: Vec<u32>, partial: bool },
    Thm { value: u32, all: Vec<u32> },
    Opaque { value: u32, all: Vec<u32> },
    Quot(u8),
    Induct { nparams: u32, nindices: u32, all: Vec<u32>, ctors: Vec<u32>, is_rec: bool, reflexive: bool, nnested: u32 },
    Ctor { induct: u32, cidx: u32, nparams: u32, nfields: u32 },
    Rec { all: Vec<u32>, nparams: u32, nindices: u32, nmotives: u32, nminors: u32, rules: Vec<ModRecRule>, k: bool },
}

struct ModConst {
    name: u32,
    lparams: Vec<u32>,
    ty: u32,
    kind: ModKind,
    unsafe_: bool,
    /// Deduplicated local `ModName` indices of constants referenced by this declaration.
    used_consts: Vec<u32>,
}

struct DecodedMod {
    consts: Vec<ModConst>,
    arena: ModArena,
    unexposed_defs: Vec<u32>,
}

/// Resolved module source for parallel worker decoding.
#[derive(Clone)]
pub(super) enum ModSource {
    Olean(PathBuf),
    ReleaseCore(usize),
}

/// Extract `(is_module, imports)` from a verified `.olean` part root without shape-checking unused `constants`/`entries`.
fn check_part_header<'a>(root: Ref<'a>) -> Result<(bool, Ref<'a, Array<lean::Import>>), String> {
    match Ctor::of(root) {
        Ctor::Heap { tag: 0, objs: 7, size } if size >= 65 => {}
        c => return Err(format!("a Lean.ModuleData: {c}")),
    }
    let is_module = root.scalar_field::<u8>(7, 0) != 0;
    let imports = root.field(0).check_shape::<Array<lean::Import>>()?;
    Ok((is_module, imports))
}

/// Extract `(is_module, imports, constants)` from a verified `.olean` part root, skipping `entries` and `ConstTrie`.
fn check_part_constants<'a>(
    root: Ref<'a>,
) -> Result<(bool, Ref<'a, Array<lean::Import>>, Ref<'a, Array<lean::ConstantInfo>>), String> {
    let (is_module, imports) = check_part_header(root)?;
    let constants = root.field(2).check_shape::<Array<lean::ConstantInfo>>()?;
    Ok((is_module, imports, constants))
}

fn decode_imports_array(imports: Ref<'_, Array<lean::Import>>) -> Vec<PlanImport> {
    imports
        .iter()
        .map(|imp| PlanImport {
            module: crate::name::lean_module_text(imp.module()),
            import_all: imp.import_all(),
            is_exported: imp.is_exported(),
            is_meta: imp.is_meta(),
        })
        .collect()
}

/// Read only `is_module` and imports from a module source (for fast parallel BFS discovery).
fn read_module_meta(
    module: &str,
    source: &ModSource,
    release_core: Option<&DependencySet>,
    all_parts: bool,
) -> Result<(bool, Vec<PlanImport>), String> {
    match source {
        ModSource::Olean(olean) => {
            let mut files: Vec<PathBuf> = vec![olean.clone()];
            if all_parts {
                let s_file = adjust_olean_level(olean, ".server");
                if s_file.is_file() {
                    files.push(s_file);
                    let p_file = adjust_olean_level(olean, ".private");
                    if p_file.is_file() {
                        files.push(p_file);
                    }
                }
            }
            let refs: Vec<&Path> = files.iter().map(PathBuf::as_path).collect();
            let image = Image::read_unhashed(&refs, &STOCK_TOOLCHAIN).map_err(|r| r.0)?;
            let n = files.len();
            let (mut is_module, imp0) = check_part_header(image.root(0)).map_err(|e| format!("{module} part 0: {e}"))?;
            let mut imports = decode_imports_array(imp0);
            if n > 1 {
                let mut seen: FxHashSet<(String, bool, bool, bool)> =
                    imports.iter().map(|i| (i.module.clone(), i.import_all, i.is_exported, i.is_meta)).collect();
                for i in 1..n {
                    let (im, imps) = check_part_header(image.root(i)).map_err(|e| format!("{module} part {i}: {e}"))?;
                    if i == n - 1 {
                        is_module = im;
                    }
                    for imp in decode_imports_array(imps) {
                        if seen.insert((imp.module.clone(), imp.import_all, imp.is_exported, imp.is_meta)) {
                            imports.push(imp);
                        }
                    }
                }
            }
            Ok((is_module, imports))
        }
        ModSource::ReleaseCore(k) => {
            let set = release_core.expect("release core set present");
            let art = set.modules[*k].open_whole();
            let mod_bytes = art.section(ArtifactSection::Module).map_err(|e| format!("{module}: {e}"))?;
            let md: LeapModuleData =
                serde_json::from_slice(mod_bytes).map_err(|e| format!("{module}: decode ModuleData: {e}"))?;
            let is_module = md.visibility.get("module").and_then(|v| v.as_bool()).unwrap_or(false);
            let imports = md
                .imports
                .iter()
                .map(|i| PlanImport {
                    module: i.module.clone(),
                    import_all: i.all,
                    is_exported: i.exported,
                    is_meta: false,
                })
                .collect();
            Ok((is_module, imports))
        }
    }
}

struct ModOleanDecoder<'a> {
    arena: &'a mut ModArena,
    name_memo: FxHashMap<usize, u32>,
    level_memo: FxHashMap<usize, u32>,
    expr_memo: FxHashMap<usize, u32>,
}

impl<'a> ModOleanDecoder<'a> {
    fn new(arena: &'a mut ModArena) -> Self {
        Self {
            arena,
            name_memo: FxHashMap::default(),
            level_memo: FxHashMap::default(),
            expr_memo: FxHashMap::default(),
        }
    }

    fn name(&mut self, n: Ref<'_, lean::Name>) -> Result<u32, String> {
        let raw = n.erase();
        if raw.is_scalar() {
            return Ok(0);
        }
        let addr = raw.addr();
        if let Some(&cached) = self.name_memo.get(&addr) {
            return Ok(cached);
        }
        let res = match n.view() {
            lean::NameView::Anonymous => 0,
            lean::NameView::Str(s) => {
                let pre = self.name(s.pre())?;
                self.arena.intern_name(ModName::Str(pre, s.str().as_str().into()))
            }
            lean::NameView::Num(num) => {
                let pre = self.name(num.pre())?;
                let v = num.i().small().ok_or_else(|| "numeric name component exceeds u64".to_string())?;
                self.arena.intern_name(ModName::Num(pre, v as u64))
            }
        };
        self.name_memo.insert(addr, res);
        Ok(res)
    }

    fn name_list(&mut self, l: Ref<'_, List<lean::Name>>) -> Result<Vec<u32>, String> {
        let mut out = Vec::new();
        for n in l.iter() {
            out.push(self.name(n)?);
        }
        Ok(out)
    }

    fn level(&mut self, o: Ref<'_>) -> Result<u32, String> {
        if o.is_scalar() {
            return Ok(0);
        }
        let addr = o.addr();
        if let Some(&cached) = self.level_memo.get(&addr) {
            return Ok(cached);
        }
        let res = match o.tag() {
            0 => 0,
            1 => {
                let u = self.level(o.field(0))?;
                self.arena.push_level(ModLevel::Succ(u))
            }
            2 => {
                let u = self.level(o.field(0))?;
                let v = self.level(o.field(1))?;
                self.arena.push_level(ModLevel::Max(u, v))
            }
            3 => {
                let u = self.level(o.field(0))?;
                let v = self.level(o.field(1))?;
                self.arena.push_level(ModLevel::IMax(u, v))
            }
            4 => {
                let n_ref = o.field(0).downcast::<lean::Name>().map_err(|e| e.to_string())?;
                let n = self.name(n_ref)?;
                self.arena.push_level(ModLevel::Param(n))
            }
            5 => return Err("unexpected level metavariable in .olean".into()),
            t => return Err(format!("unexpected level tag {t} in .olean")),
        };
        self.level_memo.insert(addr, res);
        Ok(res)
    }

    fn expr(&mut self, root: Ref<'_>) -> Result<u32, String> {
        let mut stack: Vec<(Ref<'_>, bool)> = vec![(root, false)];
        let mut lv_buf: SmallVec<[u32; 8]> = SmallVec::new();
        while let Some((o, expanded)) = stack.pop() {
            if o.is_scalar() {
                return Err("unexpected scalar object as Expr in .olean".into());
            }
            let addr = o.addr();
            if self.expr_memo.contains_key(&addr) {
                continue;
            }
            let t = o.tag();
            if !expanded {
                match t {
                    5 => {
                        stack.push((o, true));
                        stack.push((o.field(1), false));
                        stack.push((o.field(0), false));
                        continue;
                    }
                    6 | 7 => {
                        stack.push((o, true));
                        stack.push((o.field(2), false));
                        stack.push((o.field(1), false));
                        continue;
                    }
                    8 => {
                        stack.push((o, true));
                        stack.push((o.field(3), false));
                        stack.push((o.field(2), false));
                        stack.push((o.field(1), false));
                        continue;
                    }
                    10 => {
                        stack.push((o, true));
                        stack.push((o.field(1), false));
                        continue;
                    }
                    11 => {
                        stack.push((o, true));
                        stack.push((o.field(2), false));
                        continue;
                    }
                    _ => {}
                }
            }
            let built = match t {
                0 => {
                    let idx = o.field(0);
                    let i = if idx.is_scalar() {
                        u32::try_from(idx.unbox()).map_err(|_| "bvar index exceeds u32".to_string())?
                    } else {
                        let nat = idx.downcast::<Nat>().map_err(|e| e.to_string())?;
                        nat.to_machine::<u32>().ok_or_else(|| "bvar index exceeds u32".to_string())?
                    };
                    self.arena.push_expr(ModExpr::BVar(i))
                }
                1 => return Err("unexpected free variable in .olean constant".into()),
                2 => return Err("unexpected metavariable in .olean constant".into()),
                3 => {
                    let l = self.level(o.field(0))?;
                    self.arena.push_expr(ModExpr::Sort(l))
                }
                4 => {
                    let n_ref = o.field(0).downcast::<lean::Name>().map_err(|e| e.to_string())?;
                    let n = self.name(n_ref)?;
                    let mut l = o.field(1);
                    if l.is_scalar() {
                        self.arena.push_expr(ModExpr::Const(n, 0, 0))
                    } else {
                        lv_buf.clear();
                        while !l.is_scalar() {
                            lv_buf.push(self.level(l.field(0))?);
                            l = l.field(1);
                        }
                        let (start, len) = self.arena.push_u32_slice(&lv_buf);
                        self.arena.push_expr(ModExpr::Const(n, start, len))
                    }
                }
                5 => {
                    let f = self.expr_memo[&o.field(0).addr()];
                    let a = self.expr_memo[&o.field(1).addr()];
                    self.arena.push_expr(ModExpr::App(f, a))
                }
                6 => {
                    let ty = self.expr_memo[&o.field(1).addr()];
                    let b = self.expr_memo[&o.field(2).addr()];
                    self.arena.push_expr(ModExpr::Lam(ty, b))
                }
                7 => {
                    let ty = self.expr_memo[&o.field(1).addr()];
                    let b = self.expr_memo[&o.field(2).addr()];
                    self.arena.push_expr(ModExpr::Pi(ty, b))
                }
                8 => {
                    let ty = self.expr_memo[&o.field(1).addr()];
                    let v = self.expr_memo[&o.field(2).addr()];
                    let b = self.expr_memo[&o.field(3).addr()];
                    self.arena.push_expr(ModExpr::Let(ty, v, b))
                }
                9 => {
                    let l = o.field(0);
                    let v = l.field(0);
                    if l.tag() == 0 {
                        if v.is_scalar() {
                            self.arena.push_expr(ModExpr::Nat(v.unbox() as u64))
                        } else {
                            let big = lean_rt::prims::num::big(v)
                                .to_biguint()
                                .ok_or_else(|| "negative nat literal in .olean".to_string())?;
                            self.arena.push_expr(ModExpr::BigNat(Box::new(big)))
                        }
                    } else {
                        self.arena.push_expr(ModExpr::Str(v.str().into()))
                    }
                }
                10 => {
                    // Unwrap MData transparently.
                    self.expr_memo[&o.field(1).addr()]
                }
                11 => {
                    let s_ref = o.field(0).downcast::<lean::Name>().map_err(|e| e.to_string())?;
                    let s = self.name(s_ref)?;
                    let idx = o.field(1);
                    let y = self.expr_memo[&o.field(2).addr()];
                    let i = if idx.is_scalar() {
                        u32::try_from(idx.unbox()).map_err(|_| "proj index exceeds u32".to_string())?
                    } else {
                        let nat = idx.downcast::<Nat>().map_err(|e| e.to_string())?;
                        nat.to_machine::<u32>().ok_or_else(|| "proj index exceeds u32".to_string())?
                    };
                    self.arena.push_expr(ModExpr::Proj(s, i, y))
                }
                other => return Err(format!("unexpected Expr tag {other} in .olean")),
            };
            self.expr_memo.insert(addr, built);
        }
        Ok(self.expr_memo[&root.addr()])
    }

    fn count_u32(n: Ref<'_, Nat>, what: &str) -> Result<u32, String> {
        n.small()
            .and_then(|v| u32::try_from(v).ok())
            .ok_or_else(|| format!("{what}: not a count below 2^32"))
    }

    fn constant(&mut self, info: Ref<'_, lean::ConstantInfo>) -> Result<ModConst, String> {
        use lean::ConstantInfoView as V;
        let cv = match info.view() {
            V::AxiomInfo(c) => c.val().to_constant_val(),
            V::DefnInfo(c) => c.val().to_constant_val(),
            V::ThmInfo(c) => c.val().to_constant_val(),
            V::OpaqueInfo(c) => c.val().to_constant_val(),
            V::QuotInfo(c) => c.val().to_constant_val(),
            V::InductInfo(c) => c.val().to_constant_val(),
            V::CtorInfo(c) => c.val().to_constant_val(),
            V::RecInfo(c) => c.val().to_constant_val(),
        };
        let name = self.name(cv.name())?;
        let lparams = self.name_list(cv.level_params())?;
        let ty = self.expr(cv.type_().erase())?;
        let (kind, unsafe_) = match info.view() {
            V::AxiomInfo(c) => (ModKind::Axiom, c.val().is_unsafe()),
            V::DefnInfo(c) => {
                let v = c.val();
                let hints = match v.hints().view() {
                    lean::ReducibilityHintsView::Opaque => Hints::Opaque,
                    lean::ReducibilityHintsView::Abbrev => Hints::Abbrev,
                    lean::ReducibilityHintsView::Regular(r) => Hints::Regular(r.field0()),
                };
                let safety = v.safety();
                if safety > 2 {
                    return Err(format!("{}: invalid definition safety {safety}", self.arena.display_name(name)));
                }
                let mut all = self.name_list(v.all())?;
                if all.is_empty() {
                    all.push(name);
                }
                (ModKind::Def { value: self.expr(v.value().erase())?, hints, all, partial: safety == 2 }, safety == 0)
            }
            V::ThmInfo(c) => {
                let v = c.val();
                let mut all = self.name_list(v.all())?;
                if all.is_empty() {
                    all.push(name);
                }
                (ModKind::Thm { value: self.expr(v.value().erase())?, all }, false)
            }
            V::OpaqueInfo(c) => {
                let v = c.val();
                let mut all = self.name_list(v.all())?;
                if all.is_empty() {
                    all.push(name);
                }
                (ModKind::Opaque { value: self.expr(v.value().erase())?, all }, v.is_unsafe())
            }
            V::QuotInfo(c) => {
                let q = c.val().kind();
                if q > 3 {
                    return Err(format!("{}: invalid quotient kind {q}", self.arena.display_name(name)));
                }
                (ModKind::Quot(q), false)
            }
            V::InductInfo(c) => {
                let v = c.val();
                let nparams = Self::count_u32(v.num_params(), "numParams")?;
                let nindices = Self::count_u32(v.num_indices(), "numIndices")?;
                let all = self.name_list(v.all())?;
                let ctors = self.name_list(v.ctors())?;
                let nnested = Self::count_u32(v.num_nested(), "numNested")?;
                (
                    ModKind::Induct { nparams, nindices, all, ctors, is_rec: v.is_rec(), reflexive: v.is_reflexive(), nnested },
                    v.is_unsafe(),
                )
            }
            V::CtorInfo(c) => {
                let v = c.val();
                let induct = self.name(v.induct())?;
                let cidx = Self::count_u32(v.cidx(), "cidx")?;
                let nparams = Self::count_u32(v.num_params(), "numParams")?;
                let nfields = Self::count_u32(v.num_fields(), "numFields")?;
                (ModKind::Ctor { induct, cidx, nparams, nfields }, v.is_unsafe())
            }
            V::RecInfo(c) => {
                let v = c.val();
                let all = self.name_list(v.all())?;
                let nparams = Self::count_u32(v.num_params(), "numParams")?;
                let nindices = Self::count_u32(v.num_indices(), "numIndices")?;
                let nmotives = Self::count_u32(v.num_motives(), "numMotives")?;
                let nminors = Self::count_u32(v.num_minors(), "numMinors")?;
                let mut rules = Vec::new();
                for r in v.rules().iter() {
                    rules.push(ModRecRule {
                        ctor: self.name(r.ctor())?,
                        nfields: Self::count_u32(r.nfields(), "nfields")?,
                        rhs: self.expr(r.rhs().erase())?,
                    });
                }
                (ModKind::Rec { all, nparams, nindices, nmotives, nminors, rules, k: v.k() }, v.is_unsafe())
            }
        };
        Ok(ModConst { name, lparams, ty, kind, unsafe_, used_consts: Vec::new() })
    }
}

fn mod_level_eq(arena: &ModArena, a: u32, b: u32) -> bool {
    if a == b {
        return true;
    }
    match (arena.levels[a as usize], arena.levels[b as usize]) {
        (ModLevel::Zero, ModLevel::Zero) => true,
        (ModLevel::Succ(x), ModLevel::Succ(y)) => mod_level_eq(arena, x, y),
        (ModLevel::Max(x1, y1), ModLevel::Max(x2, y2)) | (ModLevel::IMax(x1, y1), ModLevel::IMax(x2, y2)) => {
            mod_level_eq(arena, x1, x2) && mod_level_eq(arena, y1, y2)
        }
        (ModLevel::Param(n1), ModLevel::Param(n2)) => n1 == n2,
        _ => false,
    }
}

fn mod_expr_eq(arena: &ModArena, a: u32, b: u32) -> bool {
    if a == b {
        return true;
    }
    let mut stack = vec![(a, b)];
    let mut seen: FxHashSet<(u32, u32)> = FxHashSet::default();
    while let Some((x, y)) = stack.pop() {
        if x == y || !seen.insert((x, y)) {
            continue;
        }
        match (&arena.exprs[x as usize], &arena.exprs[y as usize]) {
            (ModExpr::BVar(i), ModExpr::BVar(j)) if i == j => {}
            (ModExpr::Sort(l1), ModExpr::Sort(l2)) if mod_level_eq(arena, *l1, *l2) => {}
            (ModExpr::Const(n1, s1, l1), ModExpr::Const(n2, s2, l2)) if n1 == n2 && l1 == l2 => {
                let u1 = &arena.u32_pool[*s1 as usize..(*s1 + *l1) as usize];
                let u2 = &arena.u32_pool[*s2 as usize..(*s2 + *l2) as usize];
                if !u1.iter().zip(u2).all(|(&x, &y)| mod_level_eq(arena, x, y)) {
                    return false;
                }
            }
            (ModExpr::App(f1, a1), ModExpr::App(f2, a2))
            | (ModExpr::Lam(f1, a1), ModExpr::Lam(f2, a2))
            | (ModExpr::Pi(f1, a1), ModExpr::Pi(f2, a2)) => {
                stack.push((*f1, *f2));
                stack.push((*a1, *a2));
            }
            (ModExpr::Let(t1, v1, b1), ModExpr::Let(t2, v2, b2)) => {
                stack.push((*t1, *t2));
                stack.push((*v1, *v2));
                stack.push((*b1, *b2));
            }
            (ModExpr::Nat(n1), ModExpr::Nat(n2)) if n1 == n2 => {}
            (ModExpr::BigNat(n1), ModExpr::BigNat(n2)) if n1 == n2 => {}
            (ModExpr::Nat(n1), ModExpr::BigNat(n2)) if &BigUint::from(*n1) == n2.as_ref() => {}
            (ModExpr::BigNat(n1), ModExpr::Nat(n2)) if n1.as_ref() == &BigUint::from(*n2) => {}
            (ModExpr::Str(s1), ModExpr::Str(s2)) if s1 == s2 => {}
            (ModExpr::Proj(s1, i1, e1), ModExpr::Proj(s2, i2, e2)) if s1 == s2 && i1 == i2 => {
                stack.push((*e1, *e2));
            }
            _ => return false,
        }
    }
    true
}

fn hints_eq(a: &Hints, b: &Hints) -> bool {
    match (a, b) {
        (Hints::Opaque, Hints::Opaque) | (Hints::Abbrev, Hints::Abbrev) => true,
        (Hints::Regular(x), Hints::Regular(y)) => x == y,
        _ => false,
    }
}

fn mod_const_struct_eq(arena: &ModArena, a: &ModConst, b: &ModConst) -> bool {
    if a.name != b.name || a.lparams != b.lparams || a.unsafe_ != b.unsafe_ || !mod_expr_eq(arena, a.ty, b.ty) {
        return false;
    }
    match (&a.kind, &b.kind) {
        (ModKind::Axiom, ModKind::Axiom) => true,
        (
            ModKind::Def { value: v1, hints: h1, all: a1, partial: p1 },
            ModKind::Def { value: v2, hints: h2, all: a2, partial: p2 },
        ) => p1 == p2 && hints_eq(h1, h2) && a1 == a2 && mod_expr_eq(arena, *v1, *v2),
        (ModKind::Thm { value: v1, all: a1 }, ModKind::Thm { value: v2, all: a2 }) => {
            a1 == a2 && mod_expr_eq(arena, *v1, *v2)
        }
        (ModKind::Opaque { value: v1, all: a1 }, ModKind::Opaque { value: v2, all: a2 }) => {
            a1 == a2 && mod_expr_eq(arena, *v1, *v2)
        }
        (ModKind::Quot(q1), ModKind::Quot(q2)) => q1 == q2,
        (
            ModKind::Induct { nparams: p1, nindices: i1, all: a1, ctors: c1, is_rec: r1, reflexive: x1, nnested: n1 },
            ModKind::Induct { nparams: p2, nindices: i2, all: a2, ctors: c2, is_rec: r2, reflexive: x2, nnested: n2 },
        ) => p1 == p2 && i1 == i2 && a1 == a2 && c1 == c2 && r1 == r2 && x1 == x2 && n1 == n2,
        (
            ModKind::Ctor { induct: i1, cidx: c1, nparams: p1, nfields: f1 },
            ModKind::Ctor { induct: i2, cidx: c2, nparams: p2, nfields: f2 },
        ) => i1 == i2 && c1 == c2 && p1 == p2 && f1 == f2,
        (
            ModKind::Rec { all: a1, nparams: p1, nindices: i1, nmotives: m1, nminors: mi1, rules: r1, k: k1 },
            ModKind::Rec { all: a2, nparams: p2, nindices: i2, nmotives: m2, nminors: mi2, rules: r2, k: k2 },
        ) => {
            a1 == a2
                && p1 == p2
                && i1 == i2
                && m1 == m2
                && mi1 == mi2
                && k1 == k2
                && r1.len() == r2.len()
                && r1
                    .iter()
                    .zip(r2)
                    .all(|(x, y)| x.ctor == y.ctor && x.nfields == y.nfields && mod_expr_eq(arena, x.rhs, y.rhs))
        }
        _ => false,
    }
}

fn verify_mod_part_constant(
    arena: &ModArena,
    module: &str,
    part_name: &str,
    shallow: &ModConst,
    priv_map: &FxHashMap<u32, &ModConst>,
) -> Result<(), String> {
    let dname = arena.display_name(shallow.name);
    let Some(&priv_c) = priv_map.get(&shallow.name) else {
        return Err(format!("{module}: {part_name} part declares '{dname}', absent from private part"));
    };
    if shallow.lparams != priv_c.lparams || !mod_expr_eq(arena, shallow.ty, priv_c.ty) {
        return Err(format!("{module}: {part_name} part disagrees with private part on signature of '{dname}'"));
    }
    if mod_const_struct_eq(arena, shallow, priv_c) {
        return Ok(());
    }
    if matches!(shallow.kind, ModKind::Axiom) {
        let expected_unsafe = match &priv_c.kind {
            ModKind::Thm { .. } => Some(false),
            ModKind::Def { partial, .. } => Some(priv_c.unsafe_ || *partial),
            ModKind::Opaque { .. } => Some(priv_c.unsafe_),
            _ => None,
        };
        if expected_unsafe == Some(shallow.unsafe_) {
            return Ok(());
        }
    }
    Err(format!("{module}: {part_name} part disagrees with private part on declaration '{dname}'"))
}

/// Populate `c.used_consts` for every safe non-partial constant in `consts` using epoch-stamped arrays (zero HashSet allocs).
fn compute_used_consts(arena: &ModArena, consts: &mut [ModConst]) {
    let mut expr_epoch = vec![0u32; arena.exprs.len()];
    let mut name_epoch = vec![0u32; arena.names.len()];
    let mut stack: Vec<u32> = Vec::with_capacity(256);
    let mut epoch = 0u32;

    let push_name = |name_epoch: &mut [u32], out: &mut Vec<u32>, ep: u32, n: u32| {
        if name_epoch[n as usize] != ep {
            name_epoch[n as usize] = ep;
            out.push(n);
        }
    };

    for c in consts.iter_mut() {
        let is_partial = matches!(c.kind, ModKind::Def { partial: true, .. });
        if c.unsafe_ || is_partial {
            continue;
        }
        epoch += 1;
        stack.clear();
        let mut out = Vec::new();
        stack.push(c.ty);
        match &c.kind {
            ModKind::Def { value, .. } | ModKind::Thm { value, .. } | ModKind::Opaque { value, .. } => {
                stack.push(*value);
            }
            ModKind::Ctor { induct, .. } => {
                push_name(&mut name_epoch, &mut out, epoch, *induct);
            }
            ModKind::Rec { all, rules, .. } => {
                for &a in all {
                    push_name(&mut name_epoch, &mut out, epoch, a);
                }
                for r in rules {
                    push_name(&mut name_epoch, &mut out, epoch, r.ctor);
                    stack.push(r.rhs);
                }
            }
            _ => {}
        }
        while let Some(e) = stack.pop() {
            if expr_epoch[e as usize] == epoch {
                continue;
            }
            expr_epoch[e as usize] = epoch;
            match &arena.exprs[e as usize] {
                ModExpr::Const(n, _, _) => push_name(&mut name_epoch, &mut out, epoch, *n),
                ModExpr::App(f, a) | ModExpr::Lam(f, a) | ModExpr::Pi(f, a) => {
                    stack.push(*f);
                    stack.push(*a);
                }
                ModExpr::Let(t, v, b) => {
                    stack.push(*t);
                    stack.push(*v);
                    stack.push(*b);
                }
                ModExpr::Proj(s, _, inner) => {
                    push_name(&mut name_epoch, &mut out, epoch, *s);
                    stack.push(*inner);
                }
                _ => {}
            }
        }
        c.used_consts = out;
    }
}

/// Convert a single `Store`-decoded release-core module into `DecodedMod` (run in worker thread; local `Store` dropped).
fn decode_release_core_mod(module: &str, set: &DependencySet, k: usize) -> Result<DecodedMod, String> {
    let art = set.modules[k].open_whole();
    let mod_bytes = art.section(ArtifactSection::Module).map_err(|e| format!("{module}: {e}"))?;
    let md: LeapModuleData =
        serde_json::from_slice(mod_bytes).map_err(|e| format!("{module}: decode ModuleData: {e}"))?;
    let is_module = md.visibility.get("module").and_then(|v| v.as_bool()).unwrap_or(false);
    let sec = ConstSection::of_artifact(&art).map_err(|e| format!("{module}: {e}"))?;

    let mut st = Store::empty();
    let mut memo = DecodeMemo::default();
    let empty_renames = FxHashMap::default();
    let mut sink = MutStoreSink { st: &mut st, persist: false, renamed: &empty_renames };
    let mut st_consts: Vec<Const> = Vec::with_capacity(sec.const_count());
    for i in 0..sec.const_count() {
        st_consts.push(sec.decode_const(i, None, &mut sink, &mut memo));
    }

    let mut arena = ModArena::new();
    let mut name_map: FxHashMap<Name, u32> = FxHashMap::default();
    let mut lv_map: FxHashMap<Level, u32> = FxHashMap::default();
    let mut ex_map: FxHashMap<Expr, u32> = FxHashMap::default();

    fn tr_name(st: &Store, arena: &mut ModArena, map: &mut FxHashMap<Name, u32>, n: Name) -> u32 {
        if n == Name::ANON {
            return 0;
        }
        if let Some(&id) = map.get(&n) {
            return id;
        }
        let pre = tr_name(st, arena, map, st.names.prefix(n));
        let mn = match st.names.part(n) {
            Part::Str(s) => ModName::Str(pre, st.names.sym_str(s).into()),
            Part::Num(k) => ModName::Num(pre, k),
        };
        let id = arena.intern_name(mn);
        map.insert(n, id);
        id
    }

    fn tr_lv(
        st: &Store,
        arena: &mut ModArena,
        nmap: &mut FxHashMap<Name, u32>,
        lmap: &mut FxHashMap<Level, u32>,
        l: Level,
    ) -> u32 {
        if let Some(&id) = lmap.get(&l) {
            return id;
        }
        let ml = match st.lv.get(l) {
            LNode::Zero => ModLevel::Zero,
            LNode::Succ(u) => ModLevel::Succ(tr_lv(st, arena, nmap, lmap, u)),
            LNode::Max(u, v) => ModLevel::Max(tr_lv(st, arena, nmap, lmap, u), tr_lv(st, arena, nmap, lmap, v)),
            LNode::IMax(u, v) => ModLevel::IMax(tr_lv(st, arena, nmap, lmap, u), tr_lv(st, arena, nmap, lmap, v)),
            LNode::Param(n) => ModLevel::Param(tr_name(st, arena, nmap, n)),
            LNode::MVar(_) => ModLevel::Zero,
        };
        let id = arena.push_level(ml);
        lmap.insert(l, id);
        id
    }

    fn tr_expr(
        st: &Store,
        arena: &mut ModArena,
        nmap: &mut FxHashMap<Name, u32>,
        lmap: &mut FxHashMap<Level, u32>,
        emap: &mut FxHashMap<Expr, u32>,
        root: Expr,
    ) -> Result<u32, String> {
        let mut stack: Vec<(Expr, bool)> = vec![(root, false)];
        let mut lv_buf: SmallVec<[u32; 8]> = SmallVec::new();
        while let Some((e, exp)) = stack.pop() {
            if emap.contains_key(&e) {
                continue;
            }
            if !exp {
                match st.get(e) {
                    E::App(f, a) | E::Lam(_, _, f, a) | E::Pi(_, _, f, a) => {
                        stack.push((e, true));
                        stack.push((a, false));
                        stack.push((f, false));
                        continue;
                    }
                    E::Let(_, t, v, b, _) => {
                        stack.push((e, true));
                        stack.push((b, false));
                        stack.push((v, false));
                        stack.push((t, false));
                        continue;
                    }
                    E::MData(_, x) | E::Proj(_, _, x) => {
                        stack.push((e, true));
                        stack.push((x, false));
                        continue;
                    }
                    _ => {}
                }
            }
            let id = match st.get(e) {
                E::BVar(i) => arena.push_expr(ModExpr::BVar(i)),
                E::Sort(l) => {
                    let ml = tr_lv(st, arena, nmap, lmap, l);
                    arena.push_expr(ModExpr::Sort(ml))
                }
                E::Const(n, us) => {
                    let mn = tr_name(st, arena, nmap, n);
                    let ls = st.lv.list_get(us);
                    if ls.is_empty() {
                        arena.push_expr(ModExpr::Const(mn, 0, 0))
                    } else {
                        lv_buf.clear();
                        for &l in ls {
                            lv_buf.push(tr_lv(st, arena, nmap, lmap, l));
                        }
                        let (s, len) = arena.push_u32_slice(&lv_buf);
                        arena.push_expr(ModExpr::Const(mn, s, len))
                    }
                }
                E::App(f, a) => arena.push_expr(ModExpr::App(emap[&f], emap[&a])),
                E::Lam(_, _, t, b) => arena.push_expr(ModExpr::Lam(emap[&t], emap[&b])),
                E::Pi(_, _, t, b) => arena.push_expr(ModExpr::Pi(emap[&t], emap[&b])),
                E::Let(_, t, v, b, _) => arena.push_expr(ModExpr::Let(emap[&t], emap[&v], emap[&b])),
                E::Nat(n) => arena.push_expr(ModExpr::Nat(n)),
                E::BigNat(i) => arena.push_expr(ModExpr::BigNat(Box::new(st.ex.bignats[i as usize].clone()))),
                E::Str(i) => arena.push_expr(ModExpr::Str(st.ex.strs[i as usize].as_ref().into())),
                E::MData(_, x) => emap[&x],
                E::Proj(s, idx, x) => {
                    let ms = tr_name(st, arena, nmap, s);
                    let i = idx.small().ok_or_else(|| "proj index exceeds u32".to_string())?;
                    arena.push_expr(ModExpr::Proj(ms, i, emap[&x]))
                }
                E::FVar(_) | E::MVar(_) => return Err("unexpected free/meta variable in release core".into()),
            };
            emap.insert(e, id);
        }
        Ok(emap[&root])
    }

    let mut consts = Vec::with_capacity(st_consts.len());
    for c in &st_consts {
        let name = tr_name(&st, &mut arena, &mut name_map, c.name);
        let lparams: Vec<u32> = c.lparams.iter().map(|&n| tr_name(&st, &mut arena, &mut name_map, n)).collect();
        let ty = tr_expr(&st, &mut arena, &mut name_map, &mut lv_map, &mut ex_map, c.ty)?;
        let tr_block = |blk: &crate::env::Block,
                        st: &Store,
                        arena: &mut ModArena,
                        name_map: &mut FxHashMap<Name, u32>|
         -> Vec<u32> {
            match blk {
                crate::env::Block::Alone => vec![name],
                crate::env::Block::Mutual(v) => v.iter().map(|&n| tr_name(st, arena, name_map, n)).collect(),
            }
        };
        let kind = match &c.kind {
            Kind::Axiom => ModKind::Axiom,
            Kind::Def { value, hints, all, partial } => ModKind::Def {
                value: tr_expr(&st, &mut arena, &mut name_map, &mut lv_map, &mut ex_map, *value)?,
                hints: *hints,
                all: tr_block(all, &st, &mut arena, &mut name_map),
                partial: *partial,
            },
            Kind::Thm { value, all } => ModKind::Thm {
                value: tr_expr(&st, &mut arena, &mut name_map, &mut lv_map, &mut ex_map, value.expect_ready())?,
                all: tr_block(all, &st, &mut arena, &mut name_map),
            },
            Kind::Opaque { value, all } => ModKind::Opaque {
                value: tr_expr(&st, &mut arena, &mut name_map, &mut lv_map, &mut ex_map, *value)?,
                all: tr_block(all, &st, &mut arena, &mut name_map),
            },
            Kind::Quot(q) => ModKind::Quot(*q),
            Kind::Induct { nparams, nindices, all, ctors, is_rec, reflexive, nnested } => ModKind::Induct {
                nparams: *nparams,
                nindices: *nindices,
                all: all.iter().map(|&n| tr_name(&st, &mut arena, &mut name_map, n)).collect(),
                ctors: ctors.iter().map(|&n| tr_name(&st, &mut arena, &mut name_map, n)).collect(),
                is_rec: *is_rec,
                reflexive: *reflexive,
                nnested: *nnested,
            },
            Kind::Ctor { induct, cidx, nparams, nfields } => ModKind::Ctor {
                induct: tr_name(&st, &mut arena, &mut name_map, *induct),
                cidx: *cidx,
                nparams: *nparams,
                nfields: *nfields,
            },
            Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k } => {
                let mut mrules = Vec::with_capacity(rules.len());
                for r in rules {
                    mrules.push(ModRecRule {
                        ctor: tr_name(&st, &mut arena, &mut name_map, r.ctor),
                        nfields: r.nfields,
                        rhs: tr_expr(&st, &mut arena, &mut name_map, &mut lv_map, &mut ex_map, r.rhs)?,
                    });
                }
                ModKind::Rec {
                    all: all.iter().map(|&n| tr_name(&st, &mut arena, &mut name_map, n)).collect(),
                    nparams: *nparams,
                    nindices: *nindices,
                    nmotives: *nmotives,
                    nminors: *nminors,
                    rules: mrules,
                    k: *k,
                }
            }
        };
        consts.push(ModConst { name, lparams, ty, kind, unsafe_: c.unsafe_, used_consts: Vec::new() });
    }

    let mut unexposed_defs = Vec::new();
    if is_module {
        let mut axiom_names = FxHashSet::default();
        for key in ["axioms", "absent"] {
            if let Some(arr) = md.visibility.get(key).and_then(|v| v.as_array()) {
                for v in arr {
                    if let Some(n) = super::leanchecker::parse_name_json(&mut st.names, v) {
                        axiom_names.insert(tr_name(&st, &mut arena, &mut name_map, n));
                    }
                }
            }
        }
        for c in &consts {
            if let ModKind::Def { partial: false, .. } = &c.kind
                && !c.unsafe_
                && axiom_names.contains(&c.name)
            {
                unexposed_defs.push(c.name);
            }
        }
    }

    compute_used_consts(&arena, &mut consts);
    Ok(DecodedMod { consts, arena, unexposed_defs })
}

/// Decode one module in a worker thread, verifying part consistency and dropping `Image` immediately.
fn decode_module(module: &str, source: &ModSource, release_core: Option<&DependencySet>) -> Result<DecodedMod, String> {
    match source {
        ModSource::ReleaseCore(k) => decode_release_core_mod(module, release_core.expect("release core"), *k),
        ModSource::Olean(olean) => {
            let mut files: Vec<PathBuf> = vec![olean.clone()];
            let s_file = adjust_olean_level(olean, ".server");
            let has_server = s_file.is_file();
            let p_file = adjust_olean_level(olean, ".private");
            let has_private = has_server && p_file.is_file();
            if has_server {
                files.push(s_file);
                if has_private {
                    files.push(p_file);
                }
            }
            let refs: Vec<&Path> = files.iter().map(PathBuf::as_path).collect();
            let image = Image::read_unhashed(&refs, &STOCK_TOOLCHAIN).map_err(|r| r.0)?;
            let n = files.len();
            let mut part_consts = Vec::with_capacity(n);
            let mut is_module = false;
            for i in 0..n {
                let (im, _, cs) = check_part_constants(image.root(i)).map_err(|e| format!("{module} part {i}: {e}"))?;
                if i == n - 1 {
                    is_module = im;
                }
                part_consts.push(cs);
            }

            let mut arena = ModArena::new();
            let mut dec = ModOleanDecoder::new(&mut arena);
            let mut private_consts = Vec::with_capacity(part_consts[n - 1].len());
            for c in part_consts[n - 1].iter() {
                private_consts.push(dec.constant(c)?);
            }

            let mut unexposed_defs = Vec::new();
            if n > 1 {
                let mut exported_consts = Vec::with_capacity(part_consts[0].len());
                for c in part_consts[0].iter() {
                    exported_consts.push(dec.constant(c)?);
                }
                let server_consts = if n > 2 {
                    let mut sc = Vec::with_capacity(part_consts[1].len());
                    for c in part_consts[1].iter() {
                        sc.push(dec.constant(c)?);
                    }
                    Some(sc)
                } else {
                    None
                };
                drop(dec);

                let priv_map: FxHashMap<u32, &ModConst> = private_consts.iter().map(|c| (c.name, c)).collect();
                let mut exported_is_axiom: FxHashMap<u32, bool> = FxHashMap::default();
                for ec in &exported_consts {
                    verify_mod_part_constant(&arena, module, "exported", ec, &priv_map)?;
                    exported_is_axiom.insert(ec.name, matches!(ec.kind, ModKind::Axiom));
                }
                if let Some(sc) = &server_consts {
                    for c in sc {
                        verify_mod_part_constant(&arena, module, "server", c, &priv_map)?;
                    }
                }
                if is_module {
                    for pc in &private_consts {
                        if let ModKind::Def { partial: false, .. } = &pc.kind
                            && !pc.unsafe_
                        {
                            let exported_as_axiom = matches!(exported_is_axiom.get(&pc.name), Some(true) | None);
                            if exported_as_axiom {
                                unexposed_defs.push(pc.name);
                            }
                        }
                    }
                }
            }
            drop(image);
            compute_used_consts(&arena, &mut private_consts);
            Ok(DecodedMod { consts: private_consts, arena, unexposed_defs })
        }
    }
}

/// Discovered module node from parallel BFS.
struct TopoNode {
    name: String,
    source: ModSource,
    is_module: bool,
    imports: Vec<PlanImport>,
}

/// Parallel BFS + post-order topological sort of all transitive imports of `roots`.
fn discover_topo(
    loader: &mut ModuleLoader,
    roots: &[String],
    all_parts: bool,
    report_target_err: bool,
) -> Result<Vec<TopoNode>, String> {
    let mut resolved: FxHashMap<String, ModSource> = FxHashMap::default();
    let mut metas: FxHashMap<String, (bool, Vec<PlanImport>)> = FxHashMap::default();
    let mut frontier: Vec<String> = Vec::new();
    let mut seen: FxHashSet<String> = FxHashSet::default();

    for r in roots {
        if seen.insert(r.clone()) {
            frontier.push(r.clone());
        }
    }

    let n_threads = kernel_threads().get();
    while !frontier.is_empty() {
        let mut batch: Vec<(String, ModSource)> = Vec::with_capacity(frontier.len());
        for name in &frontier {
            let src = loader.resolve_source(name).map_err(|e| {
                if report_target_err && roots.contains(name) {
                    eprintln!("leanchecker found a problem in {name}");
                }
                e
            })?;
            resolved.insert(name.clone(), src.clone());
            batch.push((name.clone(), src));
        }

        let release_core = loader.release_core_ref();
        let results: Vec<Result<(String, bool, Vec<PlanImport>), String>> = if batch.len() <= 2 {
            batch
                .iter()
                .map(|(n, s)| read_module_meta(n, s, release_core, all_parts).map(|(im, imps)| (n.clone(), im, imps)))
                .collect()
        } else {
            let cursor = AtomicUsize::new(0);
            let workers = n_threads.min(batch.len());
            let out: Vec<Mutex<Option<Result<(String, bool, Vec<PlanImport>), String>>>> =
                (0..batch.len()).map(|_| Mutex::new(None)).collect();
            std::thread::scope(|s| {
                for _ in 0..workers {
                    s.spawn(|| loop {
                        let i = cursor.fetch_add(1, Ordering::Relaxed);
                        if i >= batch.len() {
                            break;
                        }
                        let (ref name, ref src) = batch[i];
                        let r = read_module_meta(name, src, release_core, all_parts)
                            .map(|(im, imps)| (name.clone(), im, imps));
                        *out[i].lock().unwrap() = Some(r);
                    });
                }
            });
            out.into_iter().map(|m| m.into_inner().unwrap().unwrap()).collect()
        };

        let mut next_frontier = Vec::new();
        for res in results {
            let (name, is_module, imports) = res.map_err(|e| {
                if report_target_err && let Some(t) = roots.first() {
                    eprintln!("leanchecker found a problem in {t}");
                }
                e
            })?;
            for imp in &imports {
                if seen.insert(imp.module.clone()) {
                    next_frontier.push(imp.module.clone());
                }
            }
            metas.insert(name, (is_module, imports));
        }
        frontier = next_frontier;
    }

    // Deterministic DFS post-order topological sort (exact same order as sequential DFS, detecting cycles).
    let mut visited: FxHashSet<String> = FxHashSet::default();
    let mut visiting: FxHashSet<String> = FxHashSet::default();
    let mut order: Vec<String> = Vec::with_capacity(metas.len());

    fn dfs_order(
        name: &str,
        metas: &FxHashMap<String, (bool, Vec<PlanImport>)>,
        visited: &mut FxHashSet<String>,
        visiting: &mut FxHashSet<String>,
        order: &mut Vec<String>,
    ) -> Result<(), String> {
        if visited.contains(name) {
            return Ok(());
        }
        if !visiting.insert(name.to_string()) {
            return Err(format!("cyclic module import involving {name}"));
        }
        if let Some((_, imps)) = metas.get(name) {
            for imp in imps {
                dfs_order(&imp.module, metas, visited, visiting, order)?;
            }
        }
        visiting.remove(name);
        visited.insert(name.to_string());
        order.push(name.to_string());
        Ok(())
    }

    for r in roots {
        if let Err(e) = dfs_order(r, &metas, &mut visited, &mut visiting, &mut order) {
            if report_target_err {
                eprintln!("leanchecker found a problem in {r}");
            }
            return Err(e);
        }
    }

    let topo = order
        .into_iter()
        .map(|name| {
            let source = resolved.remove(&name).expect("resolved source");
            let (is_module, imports) = metas.remove(&name).expect("module meta");
            TopoNode { name, source, is_module, imports }
        })
        .collect();
    Ok(topo)
}

// ---------------------------------------------------------------------------
// Direct `ModArena` -> `leap_kernel::parse::Input` translation & post-checks
// ---------------------------------------------------------------------------

struct ModTranslator<'a> {
    arena: &'a ModArena,
    k_names: Vec<kt::Name>,
    k_levels: Vec<kt::Level>,
    k_exprs: Vec<kt::Expr>,
}

impl<'a> ModTranslator<'a> {
    fn new(arena: &'a ModArena, input: &mut Input) -> Self {
        let mut k_names = Vec::with_capacity(arena.names.len());
        k_names.push(0); // index 0 = Anon
        for mn in &arena.names[1..] {
            let kn = match mn {
                ModName::Anon => 0,
                ModName::Str(pre, s) => input.str_name(k_names[*pre as usize], s),
                ModName::Num(pre, n) => input.num_name(k_names[*pre as usize], BigUint::from(*n)),
            };
            k_names.push(kn);
        }
        let mut k_levels = vec![u32::MAX; arena.levels.len()];
        if !k_levels.is_empty() {
            k_levels[0] = input.level(KUniv::Zero);
        }
        let k_exprs = vec![u32::MAX; arena.exprs.len()];
        Self { arena, k_names, k_levels, k_exprs }
    }

    #[inline(always)]
    fn name(&self, id: u32) -> kt::Name {
        self.k_names[id as usize]
    }

    fn level(&mut self, input: &mut Input, id: u32) -> kt::Level {
        let cached = self.k_levels[id as usize];
        if cached != u32::MAX {
            return cached;
        }
        // Children always have smaller indices in `arena.levels` because `OleanDecoder::level` builds bottom-up.
        let kl = match self.arena.levels[id as usize] {
            ModLevel::Zero => input.level(KUniv::Zero),
            ModLevel::Succ(u) => {
                let ku = self.level(input, u);
                input.level(KUniv::Succ(ku))
            }
            ModLevel::Max(u, v) => {
                let ku = self.level(input, u);
                let kv = self.level(input, v);
                input.level(KUniv::Max(ku, kv))
            }
            ModLevel::IMax(u, v) => {
                let ku = self.level(input, u);
                let kv = self.level(input, v);
                input.level(KUniv::IMax(ku, kv))
            }
            ModLevel::Param(n) => input.level(KUniv::Param(self.k_names[n as usize])),
        };
        self.k_levels[id as usize] = kl;
        kl
    }

    fn expr(&mut self, input: &mut Input, root: u32) -> kt::Expr {
        let cached = self.k_exprs[root as usize];
        if cached != u32::MAX {
            return cached;
        }
        let mut stack: Vec<(u32, bool)> = vec![(root, false)];
        let mut lv_buf: SmallVec<[kt::Level; 8]> = SmallVec::new();
        while let Some((id, exp)) = stack.pop() {
            if self.k_exprs[id as usize] != u32::MAX {
                continue;
            }
            if !exp {
                match &self.arena.exprs[id as usize] {
                    ModExpr::App(f, a) | ModExpr::Lam(f, a) | ModExpr::Pi(f, a) => {
                        stack.push((id, true));
                        if self.k_exprs[*a as usize] == u32::MAX {
                            stack.push((*a, false));
                        }
                        if self.k_exprs[*f as usize] == u32::MAX {
                            stack.push((*f, false));
                        }
                        continue;
                    }
                    ModExpr::Let(t, v, b) => {
                        stack.push((id, true));
                        if self.k_exprs[*b as usize] == u32::MAX {
                            stack.push((*b, false));
                        }
                        if self.k_exprs[*v as usize] == u32::MAX {
                            stack.push((*v, false));
                        }
                        if self.k_exprs[*t as usize] == u32::MAX {
                            stack.push((*t, false));
                        }
                        continue;
                    }
                    ModExpr::Proj(_, _, inner) => {
                        if self.k_exprs[*inner as usize] == u32::MAX {
                            stack.push((id, true));
                            stack.push((*inner, false));
                            continue;
                        }
                    }
                    _ => {}
                }
            }
            let node = match &self.arena.exprs[id as usize] {
                ModExpr::BVar(i) => KNode::Bound(*i),
                ModExpr::Sort(l) => KNode::Sort(self.level(input, *l)),
                ModExpr::Const(n, start, len) => {
                    let kn = self.k_names[*n as usize];
                    if *len == 0 {
                        KNode::Const(kn, kt::universe_args(&[]))
                    } else if *len == 1 {
                        let kl = self.level(input, self.arena.u32_pool[*start as usize]);
                        KNode::Const(kn, kt::universe_args(&[kl]))
                    } else {
                        lv_buf.clear();
                        for idx in *start..(*start + *len) {
                            lv_buf.push(self.level(input, self.arena.u32_pool[idx as usize]));
                        }
                        KNode::Const(kn, kt::universe_args(&lv_buf))
                    }
                }
                ModExpr::App(f, a) => KNode::App(self.k_exprs[*f as usize], self.k_exprs[*a as usize]),
                ModExpr::Lam(t, b) => KNode::Lam(self.k_exprs[*t as usize], self.k_exprs[*b as usize]),
                ModExpr::Pi(t, b) => KNode::Pi(self.k_exprs[*t as usize], self.k_exprs[*b as usize]),
                ModExpr::Let(t, v, b) => {
                    KNode::Let(self.k_exprs[*t as usize], self.k_exprs[*v as usize], self.k_exprs[*b as usize])
                }
                ModExpr::Nat(n) => KNode::Nat(Arc::new(BigUint::from(*n))),
                ModExpr::BigNat(b) => KNode::Nat(Arc::new((**b).clone())),
                ModExpr::Str(s) => KNode::Str(Arc::new(s.to_string())),
                ModExpr::Proj(s, i, inner) => KNode::Proj(self.k_names[*s as usize], *i, self.k_exprs[*inner as usize]),
            };
            self.k_exprs[id as usize] = input.node(node);
        }
        self.k_exprs[root as usize]
    }

    fn make_sig(&mut self, input: &mut Input, c: &ModConst) -> Signature {
        let name = self.name(c.name);
        let params: Vec<kt::Name> = c.lparams.iter().map(|&p| self.name(p)).collect();
        let ty = self.expr(input, c.ty);
        Signature { name, params, ty }
    }
}

fn kernel_hints(h: &Hints) -> KHints {
    match h {
        Hints::Opaque => KHints::Opaque,
        Hints::Abbrev => KHints::Abbrev,
        Hints::Regular(n) => KHints::Regular(*n),
    }
}

fn klevel_eq_in(input: &Input, a: kt::Level, b: kt::Level) -> bool {
    if a == b {
        return true;
    }
    match (input.get_level(a), input.get_level(b)) {
        (KUniv::Zero, KUniv::Zero) => true,
        (KUniv::Succ(x), KUniv::Succ(y)) => klevel_eq_in(input, x, y),
        (KUniv::Max(x1, y1), KUniv::Max(x2, y2)) | (KUniv::IMax(x1, y1), KUniv::IMax(x2, y2)) => {
            klevel_eq_in(input, x1, x2) && klevel_eq_in(input, y1, y2)
        }
        (KUniv::Param(n1), KUniv::Param(n2)) => n1 == n2 || input.name_text(n1) == input.name_text(n2),
        _ => false,
    }
}

fn kexpr_eq_in(input: &Input, a: kt::Expr, b: kt::Expr) -> bool {
    if a == b {
        return true;
    }
    let mut stack = vec![(a, b)];
    let mut seen: FxHashSet<(kt::Expr, kt::Expr)> = FxHashSet::default();
    while let Some((x, y)) = stack.pop() {
        if x == y || !seen.insert((x, y)) {
            continue;
        }
        match (input.get_node(x), input.get_node(y)) {
            (KNode::Bound(i), KNode::Bound(j)) if i == j => {}
            (KNode::Sort(l1), KNode::Sort(l2)) if klevel_eq_in(input, l1, l2) => {}
            (KNode::Const(n1, u1), KNode::Const(n2, u2))
                if (n1 == n2 || input.name_text(n1) == input.name_text(n2))
                    && u1.len() == u2.len()
                    && u1.iter().zip(u2.iter()).all(|(&l1, &l2)| klevel_eq_in(input, l1, l2)) => {}
            (KNode::App(f1, a1), KNode::App(f2, a2))
            | (KNode::Lam(f1, a1), KNode::Lam(f2, a2))
            | (KNode::Pi(f1, a1), KNode::Pi(f2, a2)) => {
                stack.push((f1, f2));
                stack.push((a1, a2));
            }
            (KNode::Let(t1, v1, b1), KNode::Let(t2, v2, b2)) => {
                stack.push((t1, t2));
                stack.push((v1, v2));
                stack.push((b1, b2));
            }
            (KNode::Nat(n1), KNode::Nat(n2)) if n1 == n2 => {}
            (KNode::Str(s1), KNode::Str(s2)) if s1 == s2 => {}
            (KNode::Proj(s1, i1, e1), KNode::Proj(s2, i2, e2))
                if (s1 == s2 || input.name_text(s1) == input.name_text(s2)) && i1 == i2 =>
            {
                stack.push((e1, e2));
            }
            _ => return false,
        }
    }
    true
}

fn kname_eq_in(input: &Input, a: kt::Name, b: kt::Name) -> bool {
    a == b || input.name_text(a) == input.name_text(b)
}

fn kparams_eq_in(input: &Input, a: &[kt::Name], b: &[kt::Name]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(&x, &y)| kname_eq_in(input, x, y))
}

/// Declare all four canonical quotient primitives directly in `Input` without a `Store`.
fn declare_canonical_quotient_k(input: &mut Input) -> Result<(), String> {
    let u = input.str_name(0, "u");
    let v = input.str_name(0, "v");
    let lu = input.level(KUniv::Param(u));
    let lv = input.level(KUniv::Param(v));
    let zero = input.level(KUniv::Zero);
    let prop = input.node(KNode::Sort(zero));
    let sort_u = input.node(KNode::Sort(lu));
    let sort_v = input.node(KNode::Sort(lv));

    let b0 = input.node(KNode::Bound(0));
    let b1 = input.node(KNode::Bound(1));
    let b2 = input.node(KNode::Bound(2));
    let b3 = input.node(KNode::Bound(3));
    let b4 = input.node(KNode::Bound(4));
    let b5 = input.node(KNode::Bound(5));

    let eq_n = input.str_name(0, "Eq");
    let quot_n = input.str_name(0, "Quot");
    let quot_mk_n = input.str_name(quot_n, "mk");
    let quot_lift_n = input.str_name(quot_n, "lift");
    let quot_ind_n = input.str_name(quot_n, "ind");

    let quot_u = input.node(KNode::Const(quot_n, kt::universe_args(&[lu])));
    let quot_mk_u = input.node(KNode::Const(quot_mk_n, kt::universe_args(&[lu])));
    let eq_v = input.node(KNode::Const(eq_v_name(eq_n), kt::universe_args(&[lv])));

    // rel_ty(α) = α -> α -> Prop
    let rel_ty_a0 = {
        let inner = input.node(KNode::Pi(b1, prop));
        input.node(KNode::Pi(b0, inner))
    };

    // Quot.{u} : {α : Sort u} -> (r : α -> α -> Prop) -> Sort u
    let quot_ty = {
        let p1 = input.node(KNode::Pi(rel_ty_a0, sort_u));
        input.node(KNode::Pi(sort_u, p1))
    };

    // Quot.mk.{u} : {α : Sort u} -> (r : α -> α -> Prop) -> α -> Quot.{u} α r
    let quot_mk_ty = {
        let q_a_r = {
            let qa = input.node(KNode::App(quot_u, b2));
            input.node(KNode::App(qa, b1))
        };
        let p2 = input.node(KNode::Pi(b1, q_a_r));
        let p1 = input.node(KNode::Pi(rel_ty_a0, p2));
        input.node(KNode::Pi(sort_u, p1))
    };

    // Quot.lift.{u, v} : {α : Sort u} → {r : α → α → Prop} → {β : Sort v} → (f : α → β)
    //   → (∀ a b, r a b → Eq.{v} β (f a) (f b)) → Quot.{u} α r → β
    let quot_lift_ty = {
        let f_ty = input.node(KNode::Pi(b2, b1));
        // Under α(6), r(5), β(4), f(3), a(2), b(1), _ : r a b(0): Eq.{v} β(4) (f(3) a(2)) (f(3) b(1))
        let f_a = input.node(KNode::App(b3, b2));
        let f_b = input.node(KNode::App(b3, b1));
        let eq_fa_fb = {
            let e1 = input.node(KNode::App(eq_v, b4));
            let e2 = input.node(KNode::App(e1, f_a));
            input.node(KNode::App(e2, f_b))
        };
        // Under α(5), r(4), β(3), f(2), a(1), b(0): r a b = #4 #1 #0
        let r_a_b = {
            let ra = input.node(KNode::App(b4, b1));
            input.node(KNode::App(ra, b0))
        };
        let h_body = input.node(KNode::Pi(r_a_b, eq_fa_fb));
        let h_b = input.node(KNode::Pi(b4, h_body));
        let h_ty = input.node(KNode::Pi(b3, h_b));
        let q_a_r = {
            let qa = input.node(KNode::App(quot_u, b4));
            input.node(KNode::App(qa, b3))
        };
        let res = input.node(KNode::Pi(q_a_r, b3));
        let p4 = input.node(KNode::Pi(h_ty, res));
        let p3 = input.node(KNode::Pi(f_ty, p4));
        let p2 = input.node(KNode::Pi(sort_v, p3));
        let p1 = input.node(KNode::Pi(rel_ty_a0, p2));
        input.node(KNode::Pi(sort_u, p1))
    };

    // Quot.ind.{u} : ∀ {α : Sort u} {r : α -> α -> Prop} {β : Quot.{u} α r -> Prop},
    //   (∀ (a : α), β (Quot.mk.{u} α r a)) -> ∀ (q : Quot.{u} α r), β q
    let quot_ind_ty = {
        let q_a_r_2 = {
            let qa = input.node(KNode::App(quot_u, b1));
            input.node(KNode::App(qa, b0))
        };
        let beta_ty = input.node(KNode::Pi(q_a_r_2, prop));
        let mk_a = {
            let m1 = input.node(KNode::App(quot_mk_u, b3));
            let m2 = input.node(KNode::App(m1, b2));
            input.node(KNode::App(m2, b0))
        };
        let b_mk_a = input.node(KNode::App(b1, mk_a));
        let h_ty = input.node(KNode::Pi(b2, b_mk_a));
        let q_a_r_4 = {
            let qa = input.node(KNode::App(quot_u, b3));
            input.node(KNode::App(qa, b2))
        };
        let b_q = input.node(KNode::App(b2, b0));
        let res = input.node(KNode::Pi(q_a_r_4, b_q));
        let p3 = input.node(KNode::Pi(h_ty, res));
        let p2 = input.node(KNode::Pi(beta_ty, p3));
        let p1 = input.node(KNode::Pi(rel_ty_a0, p2));
        input.node(KNode::Pi(sort_u, p1))
    };

    for (name, params, ty, kind) in [
        (quot_n, vec![u], quot_ty, QuotientKind::Type),
        (quot_mk_n, vec![u], quot_mk_ty, QuotientKind::Constructor),
        (quot_lift_n, vec![u, v], quot_lift_ty, QuotientKind::Lift),
        (quot_ind_n, vec![u], quot_ind_ty, QuotientKind::Induction),
    ] {
        input
            .declare(Declaration::Quotient { signature: Signature { name, params, ty }, kind })
            .map_err(|e| e.to_string())?;
    }
    let _ = b5;
    Ok(())
}

#[inline(always)]
fn eq_v_name(eq_n: kt::Name) -> kt::Name {
    eq_n
}

// ---------------------------------------------------------------------------
// Post-flush verification records stored directly as `kt::*` handles (tiny RAM)
// ---------------------------------------------------------------------------

struct PostInduct {
    name: kt::Name,
    lparams: Vec<kt::Name>,
    ty: kt::Expr,
    unsafe_: bool,
    nparams: u32,
    nindices: u32,
    all: Vec<kt::Name>,
    ctors: Vec<kt::Name>,
    is_rec: bool,
    reflexive: bool,
    nnested: u32,
}

struct PostCtor {
    name: kt::Name,
    lparams: Vec<kt::Name>,
    ty: kt::Expr,
    unsafe_: bool,
    induct: kt::Name,
    cidx: u32,
    nparams: u32,
    nfields: u32,
}

struct PostRecRule {
    ctor: kt::Name,
    nfields: u32,
    rhs: kt::Expr,
}

struct PostRec {
    name: kt::Name,
    lparams: Vec<kt::Name>,
    ty: kt::Expr,
    unsafe_: bool,
    all: Vec<kt::Name>,
    nparams: u32,
    nindices: u32,
    nmotives: u32,
    nminors: u32,
    rules: Vec<PostRecRule>,
    k: bool,
}

struct PostQuot {
    name: kt::Name,
    lparams: Vec<kt::Name>,
    ty: kt::Expr,
    unsafe_: bool,
    kind: u8,
}

struct DupThmProof {
    name: kt::Name,
    lparams: Vec<kt::Name>,
    ty: kt::Expr,
    val: kt::Expr,
}

#[derive(Default)]
struct PostChecks {
    inducts: Vec<PostInduct>,
    ctors: Vec<PostCtor>,
    recs: Vec<PostRec>,
    quots: Vec<PostQuot>,
    dup_thm_proofs: Vec<DupThmProof>,
    /// All safe non-partial constant names seen (for recursor existence check).
    all_const_names: FxHashSet<kt::Name>,
}

fn verify_post_checks(input: &mut Input, post: &PostChecks) -> Result<(), String> {
    let ctor_names: FxHashSet<kt::Name> = post.ctors.iter().map(|c| c.name).collect();
    let rec_names: FxHashSet<kt::Name> = post.recs.iter().map(|r| r.name).collect();
    let mut expected_rec_all: FxHashMap<kt::Name, Vec<kt::Name>> = FxHashMap::default();

    for ind in &post.inducts {
        let dname = input.name_text(ind.name).to_string();
        let vis = input.visible_constant(ind.name);
        let Ok(kdecl) = input.get_decl(vis).cloned() else {
            return Err(format!("No such inductive {dname}"));
        };
        let KKind::Inductive { params, indices, ctors: kctors, recursive, reflexive: kref, nested, all: kall, .. } =
            &kdecl.kind
        else {
            return Err(format!("Invalid inductive {dname}"));
        };
        let all_match = kall.len() == ind.all.len()
            && kall.iter().zip(&ind.all).all(|(&kn, &sn)| kname_eq_in(input, sn, kn));
        let ctors_match = kctors.len() == ind.ctors.len()
            && kctors.iter().zip(&ind.ctors).all(|(&kn, &sn)| kname_eq_in(input, sn, kn));
        let ok = kparams_eq_in(input, &ind.lparams, &kdecl.params)
            && kexpr_eq_in(input, ind.ty, kdecl.ty)
            && kdecl.unsafe_ == ind.unsafe_
            && *params == ind.nparams as usize
            && *indices == ind.nindices as usize
            && *recursive == ind.is_rec
            && *kref == ind.reflexive
            && *nested == ind.nnested as usize
            && all_match
            && ctors_match;
        if !ok {
            return Err(format!("Invalid inductive {dname}"));
        }
        for &cn in &ind.ctors {
            if !ctor_names.contains(&cn) {
                return Err(format!("No such constructor {}", input.name_text(cn)));
            }
        }
        let rec_name = input.str_name(ind.name, "rec");
        let rec_vis = input.visible_constant(rec_name);
        if input.get_decl(rec_vis).is_ok() {
            expected_rec_all.insert(rec_name, ind.all.clone());
            if !rec_names.contains(&rec_name) && !post.all_const_names.contains(&rec_name) {
                return Err(format!("No such recursor {}", input.name_text(rec_name)));
            }
        }
        if *nested > 0 && ind.all.first() == Some(&ind.name) {
            for i in 1..=*nested {
                let nrec = input.str_name(ind.name, &format!("rec_{i}"));
                let nrec_vis = input.visible_constant(nrec);
                if input.get_decl(nrec_vis).is_ok() {
                    expected_rec_all.insert(nrec, ind.all.clone());
                    if !rec_names.contains(&nrec) && !post.all_const_names.contains(&nrec) {
                        return Err(format!("No such recursor {}", input.name_text(nrec)));
                    }
                }
            }
        }
    }

    for c in &post.ctors {
        let dname = input.name_text(c.name).to_string();
        let vis = input.visible_constant(c.name);
        let Ok(kdecl) = input.get_decl(vis).cloned() else {
            return Err(format!("No such constructor {dname}"));
        };
        let KKind::Constructor { induct: kinduct, params, fields } = &kdecl.kind else {
            return Err(format!("No such constructor {dname}"));
        };
        let kth_ctor = input.get_decl(*kinduct).ok().and_then(|id| match &id.kind {
            KKind::Inductive { ctors: kctors, .. } => kctors.get(c.cidx as usize).copied(),
            _ => None,
        });
        let cidx_ok = kth_ctor.is_some_and(|kn| kname_eq_in(input, c.name, kn));
        let ok = kparams_eq_in(input, &c.lparams, &kdecl.params)
            && kexpr_eq_in(input, c.ty, kdecl.ty)
            && kdecl.unsafe_ == c.unsafe_
            && kname_eq_in(input, c.induct, *kinduct)
            && *params == c.nparams as usize
            && *fields == c.nfields as usize
            && cidx_ok;
        if !ok {
            return Err(format!("Invalid constructor {dname}"));
        }
    }

    for r in &post.recs {
        let dname = input.name_text(r.name).to_string();
        let vis = input.visible_constant(r.name);
        let Ok(kdecl) = input.get_decl(vis).cloned() else {
            return Err(format!("No such recursor {dname}"));
        };
        let KKind::Recursor { params, indices, motives, minors, rules: krules, k: kk, induct: kinduct } = &kdecl.kind
        else {
            return Err(format!("No such recursor {dname}"));
        };
        let all_ok = if let Some(exp_all) = expected_rec_all.get(&r.name) {
            r.all == *exp_all
        } else {
            let kall = input.get_decl(*kinduct).ok().and_then(|id| match &id.kind {
                KKind::Inductive { all: kall, .. } => Some(kall.clone()),
                _ => None,
            });
            kall.is_some_and(|kall| {
                kall.len() == r.all.len() && kall.iter().zip(&r.all).all(|(&kn, &sn)| kname_eq_in(input, sn, kn))
            })
        };
        let rules_ok = krules.len() == r.rules.len()
            && krules.iter().zip(&r.rules).all(|(kr, sr)| {
                kname_eq_in(input, sr.ctor, kr.ctor)
                    && kr.nfields == sr.nfields as usize
                    && kexpr_eq_in(input, sr.rhs, kr.rhs)
            });
        let ok = kparams_eq_in(input, &r.lparams, &kdecl.params)
            && kexpr_eq_in(input, r.ty, kdecl.ty)
            && kdecl.unsafe_ == r.unsafe_
            && *params == r.nparams as usize
            && *indices == r.nindices as usize
            && *motives == r.nmotives as usize
            && *minors == r.nminors as usize
            && *kk == r.k
            && all_ok
            && rules_ok;
        if !ok {
            return Err(format!("Invalid recursor {dname}"));
        }
    }

    for q in &post.quots {
        let dname = input.name_text(q.name).to_string();
        let expected_kind = match q.kind {
            0 => "type",
            1 => "ctor",
            2 => "lift",
            3 => "ind",
            _ => return Err(format!("Invalid quotient {dname}")),
        };
        let vis = input.visible_constant(q.name);
        let Ok(kdecl) = input.get_decl(vis).cloned() else {
            return Err(format!("No such quotient {dname}"));
        };
        let KKind::Quot(qk) = &kdecl.kind else {
            return Err(format!("Invalid quotient {dname}"));
        };
        let ok = qk.as_str() == expected_kind
            && kparams_eq_in(input, &q.lparams, &kdecl.params)
            && kexpr_eq_in(input, q.ty, kdecl.ty)
            && kdecl.unsafe_ == q.unsafe_;
        if !ok {
            return Err(format!("Quotient constant mismatch on: {dname}"));
        }
    }

    if !post.dup_thm_proofs.is_empty() {
        let cp = input.checkpoint().map_err(|e| e.to_string())?;
        let mut check: Result<(), String> = Ok(());
        for (idx, dup) in post.dup_thm_proofs.iter().enumerate() {
            let fresh_name = input.str_name(dup.name, &format!("_leanchecker_dup_{idx}"));
            let kn = input.declaration_name(fresh_name);
            if let Err(e) = input.declare(Declaration::Theorem {
                signature: Signature { name: kn, params: dup.lparams.clone(), ty: dup.ty },
                value: dup.val,
            }) {
                let dname = input.name_text(dup.name).to_string();
                check = Err(format!("while replaying duplicate theorem '{dname}':\n{e}"));
                break;
            }
        }
        if check.is_ok()
            && let Err(e) = input.flush()
        {
            check = Err(format!("while replaying duplicate theorems:\n{e}"));
        }
        let rb = input.rollback(cp);
        rb.map_err(|e| format!("while rolling back duplicate theorems:\n{e}"))?;
        check?;
    }

    Ok(())
}

// ---------------------------------------------------------------------------
// Bounded parallel streaming decoder over `topo`
// ---------------------------------------------------------------------------

/// Stream decoded modules strictly in topological order `0..topo.len()` while `W` worker threads decode ahead.
fn stream_topo<F>(
    topo: &[TopoNode],
    release_core: Option<&DependencySet>,
    mut on_mod: F,
) -> Result<(), String>
where
    F: FnMut(usize, DecodedMod) -> Result<(), String>,
{
    let n = topo.len();
    if n == 0 {
        return Ok(());
    }
    if n <= 2 {
        for (i, node) in topo.iter().enumerate() {
            let dm = decode_module(&node.name, &node.source, release_core)?;
            on_mod(i, dm)?;
        }
        return Ok(());
    }

    let workers = kernel_threads().get().min(n);
    // Bounded sliding window keeps at most `window` decoded modules in flight even if an early module is slow.
    let window = (workers * 4).max(32);
    let (tx, rx) = mpsc::sync_channel::<(usize, Result<DecodedMod, String>)>(window);
    let next_idx = AtomicUsize::new(0);
    let want_idx = AtomicUsize::new(0);
    let cancelled = AtomicBool::new(false);

    std::thread::scope(|s| {
        for _ in 0..workers {
            let tx = tx.clone();
            let next_idx = &next_idx;
            let want_idx = &want_idx;
            let cancelled = &cancelled;
            s.spawn(move || loop {
                if cancelled.load(Ordering::Relaxed) {
                    break;
                }
                let cur = next_idx.load(Ordering::Relaxed);
                if cur >= n {
                    break;
                }
                if cur >= want_idx.load(Ordering::Acquire) + window {
                    std::thread::sleep(Duration::from_millis(1));
                    continue;
                }
                let i = next_idx.fetch_add(1, Ordering::Relaxed);
                if i >= n {
                    break;
                }
                let node = &topo[i];
                let res = decode_module(&node.name, &node.source, release_core);
                if tx.send((i, res)).is_err() {
                    break;
                }
            });
        }
        drop(tx);

        let mut pending: BTreeMap<usize, Result<DecodedMod, String>> = BTreeMap::new();
        let mut want = 0usize;
        let mut consumer_res: Result<(), String> = Ok(());

        for (idx, res) in rx.iter() {
            pending.insert(idx, res);
            while let Some(item) = pending.remove(&want) {
                match item {
                    Ok(dm) => {
                        if let Err(e) = on_mod(want, dm) {
                            cancelled.store(true, Ordering::Relaxed);
                            consumer_res = Err(e);
                            break;
                        }
                    }
                    Err(e) => {
                        cancelled.store(true, Ordering::Relaxed);
                        consumer_res = Err(e);
                        break;
                    }
                }
                want += 1;
                want_idx.store(want, Ordering::Release);
            }
            if consumer_res.is_err() {
                break;
            }
        }
        // Drop `rx` before leaving scope so any blocked sender exits cleanly.
        drop(rx);
        consumer_res
    })
}

/// Compact bitset over topological module indices `0..n`.
#[derive(Clone)]
struct ModBitSet(Vec<u64>);

impl ModBitSet {
    fn new(n: usize) -> Self {
        Self(vec![0; n.div_ceil(64)])
    }
    fn insert(&mut self, idx: u32) {
        let i = idx as usize;
        self.0[i / 64] |= 1u64 << (i % 64);
    }
    fn union_with(&mut self, other: &Self) {
        for (a, &b) in self.0.iter_mut().zip(&other.0) {
            *a |= b;
        }
    }
    fn contains(&self, idx: u32) -> bool {
        let i = idx as usize;
        self.0.get(i / 64).is_some_and(|&w| (w & (1u64 << (i % 64))) != 0)
    }
}

/// Dense `kt::Name`-indexed ownership table for O(1) closed-world reference & duplicate-theorem checks.
#[derive(Default)]
struct FlatOwners {
    /// For each safe non-partial constant `kn`: list of `(mod_idx, Some(all) for Thm / None otherwise)`.
    owners: Vec<SmallVec<[(u32, Option<Vec<kt::Name>>); 1]>>,
}

impl FlatOwners {
    fn ensure(&mut self, kn: kt::Name) {
        let idx = kn as usize;
        if idx >= self.owners.len() {
            self.owners.resize_with(idx + 1, SmallVec::new);
        }
    }

    fn record(&mut self, kn: kt::Name, mod_idx: u32, thm_all: Option<Vec<kt::Name>>) {
        self.ensure(kn);
        self.owners[kn as usize].push((mod_idx, thm_all));
    }

    fn visible_in(&self, kn: kt::Name, trans: &ModBitSet) -> bool {
        self.owners.get(kn as usize).is_some_and(|list| list.iter().any(|(m, _)| trans.contains(*m)))
    }

    /// Returns `None` if no transitive import declares `kn`, `Some(Some(all))` if every visible imported copy
    /// is a safe theorem with identical `all`, or `Some(None)` otherwise.
    fn lookup_in<'a>(&'a self, kn: kt::Name, trans: &ModBitSet) -> Option<Option<&'a [kt::Name]>> {
        let list = self.owners.get(kn as usize)?;
        let mut found: Option<Option<&'a [kt::Name]>> = None;
        for (m, blk) in list {
            if !trans.contains(*m) {
                continue;
            }
            match found {
                None => found = Some(blk.as_deref()),
                Some(prev) => {
                    if prev != blk.as_deref() {
                        found = Some(None);
                    }
                }
            }
        }
        found
    }

    fn has_any(&self, kn: kt::Name) -> bool {
        self.owners.get(kn as usize).is_some_and(|l| !l.is_empty())
    }
}

/// Sentinel returned by flat streaming when a non-duplicate-theorem collision requires the per-module view fallback.
const FALLBACK_SENTINEL: &str = "__LEANCHECKER_FALLBACK_VIEWS__";

/// Replay one module's safe non-partial constants in intra-module dependency order directly into `input`.
#[allow(clippy::too_many_arguments)]
fn feed_module_flat(
    mod_idx: u32,
    dm: &DecodedMod,
    input: &mut Input,
    post: &mut PostChecks,
    owners: &mut FlatOwners,
    trans_imports: Option<&ModBitSet>,
    quot_declared: &mut bool,
    str_of_list: kt::Name,
    char_of_nat: kt::Name,
    eq_name: kt::Name,
    is_fresh: bool,
) -> Result<(), String> {
    let mut tr = ModTranslator::new(&dm.arena, input);

    let mut by_kname: FxHashMap<kt::Name, usize> = FxHashMap::with_capacity_and_hasher(dm.consts.len(), Default::default());
    let mut remaining: BTreeSet<kt::Name> = BTreeSet::new();
    let mut pending: FxHashSet<kt::Name> = FxHashSet::default();
    let mut mod_safe_names: FxHashSet<kt::Name> = FxHashSet::default();

    for (ci, c) in dm.consts.iter().enumerate() {
        let is_partial = matches!(c.kind, ModKind::Def { partial: true, .. });
        if !c.unsafe_ && !is_partial {
            let kn = tr.name(c.name);
            by_kname.insert(kn, ci);
            remaining.insert(kn);
            mod_safe_names.insert(kn);
            post.all_const_names.insert(kn);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn replay_one(
        kn: kt::Name,
        mod_idx: u32,
        consts: &[ModConst],
        tr: &mut ModTranslator<'_>,
        input: &mut Input,
        by_kname: &FxHashMap<kt::Name, usize>,
        remaining: &mut BTreeSet<kt::Name>,
        pending: &mut FxHashSet<kt::Name>,
        mod_safe_names: &FxHashSet<kt::Name>,
        post: &mut PostChecks,
        owners: &FlatOwners,
        trans_imports: Option<&ModBitSet>,
        quot_declared: &mut bool,
        eq_name: kt::Name,
        is_fresh: bool,
    ) -> Result<(), String> {
        if !remaining.remove(&kn) {
            return Ok(());
        }
        pending.insert(kn);
        let ci = by_kname[&kn];
        let c = &consts[ci];

        for &u in &c.used_consts {
            let dep_kn = tr.name(u);
            if !mod_safe_names.contains(&dep_kn) {
                if let Some(trans) = trans_imports
                    && !owners.visible_in(dep_kn, trans)
                {
                    let dname = input.name_text(kn).to_string();
                    let dep_name = input.name_text(dep_kn).to_string();
                    return Err(format!("while replaying declaration '{dname}':\nunknown constant '{dep_name}'"));
                }
                continue;
            }
            replay_one(
                dep_kn,
                mod_idx,
                consts,
                tr,
                input,
                by_kname,
                remaining,
                pending,
                mod_safe_names,
                post,
                owners,
                trans_imports,
                quot_declared,
                eq_name,
                is_fresh,
            )?;
        }
        if !pending.contains(&kn) {
            return Ok(());
        }

        let dname = input.name_text(kn).to_string();
        let already_declared = input.declared(kn);

        let res: Result<(), String> = (|| match &c.kind {
            ModKind::Axiom => {
                if already_declared {
                    if is_fresh {
                        return Err(FALLBACK_SENTINEL.into());
                    }
                    if trans_imports.is_some_and(|t| owners.visible_in(kn, t)) {
                        return Err(format!("environment already contains '{dname}'"));
                    }
                    return Err(FALLBACK_SENTINEL.into());
                }
                let sig = tr.make_sig(input, c);
                input.declare(Declaration::Axiom { signature: sig, unsafe_: c.unsafe_ }).map_err(|e| e.to_string())
            }
            ModKind::Def { value, hints, .. } => {
                if already_declared {
                    if is_fresh {
                        return Err(FALLBACK_SENTINEL.into());
                    }
                    if trans_imports.is_some_and(|t| owners.visible_in(kn, t)) {
                        return Err(format!("environment already contains '{dname}'"));
                    }
                    return Err(FALLBACK_SENTINEL.into());
                }
                let sig = tr.make_sig(input, c);
                let val = tr.expr(input, *value);
                input
                    .declare(Declaration::Definition {
                        signature: sig,
                        value: val,
                        hints: kernel_hints(hints),
                        safety: Safety::Safe,
                    })
                    .map_err(|e| e.to_string())
            }
            ModKind::Thm { value, all } => {
                let k_all: Vec<kt::Name> = all.iter().map(|&n| tr.name(n)).collect();
                if already_declared {
                    let sig = tr.make_sig(input, c);
                    let val = tr.expr(input, *value);
                    let visible_clash = trans_imports.is_some_and(|t| owners.visible_in(kn, t));
                    let matching_thm = if let Some(trans) = trans_imports {
                        if visible_clash {
                            owners.lookup_in(kn, trans).and_then(|o| o).is_some_and(|imp_all| imp_all == k_all.as_slice())
                        } else {
                            // Sibling module outside this module's imports: allow on flat path if every prior copy
                            // is a safe theorem with identical `all`, signature, and type; otherwise fall back to views.
                            owners.has_any(kn)
                                && owners.owners[kn as usize]
                                    .iter()
                                    .all(|(_, opt)| opt.as_deref() == Some(k_all.as_slice()))
                        }
                    } else {
                        owners.has_any(kn)
                            && owners.owners[kn as usize]
                                .iter()
                                .all(|(_, opt)| opt.as_deref() == Some(k_all.as_slice()))
                    };
                    if matching_thm
                        && let Ok(existing) = input.get_decl(kn).cloned()
                        && matches!(existing.kind, KKind::Opaque)
                        && !existing.unsafe_
                        && !existing.partial
                        && kparams_eq_in(input, &sig.params, &existing.params)
                        && kexpr_eq_in(input, sig.ty, existing.ty)
                    {
                        post.dup_thm_proofs.push(DupThmProof {
                            name: kn,
                            lparams: sig.params,
                            ty: sig.ty,
                            val,
                        });
                        return Ok(());
                    }
                    if is_fresh || !visible_clash {
                        return Err(FALLBACK_SENTINEL.into());
                    }
                    return Err(format!("environment already contains '{dname}'"));
                }
                let sig = tr.make_sig(input, c);
                let val = tr.expr(input, *value);
                input.declare(Declaration::Theorem { signature: sig, value: val }).map_err(|e| e.to_string())
            }
            ModKind::Opaque { value, .. } => {
                if already_declared {
                    if is_fresh {
                        return Err(FALLBACK_SENTINEL.into());
                    }
                    if trans_imports.is_some_and(|t| owners.visible_in(kn, t)) {
                        return Err(format!("environment already contains '{dname}'"));
                    }
                    return Err(FALLBACK_SENTINEL.into());
                }
                let sig = tr.make_sig(input, c);
                let val = tr.expr(input, *value);
                input
                    .declare(Declaration::Opaque { signature: sig, value: val, unsafe_: c.unsafe_ })
                    .map_err(|e| e.to_string())
            }
            ModKind::Induct { nparams, all, .. } => {
                if !all.contains(&c.name) {
                    return Err(format!("inductive type '{dname}' is not listed in its own `all`"));
                }
                let mut block_indices: Vec<usize> = Vec::with_capacity(all.len());
                for &an in all {
                    let akn = tr.name(an);
                    if input.declared(akn) {
                        if is_fresh || !trans_imports.is_some_and(|t| owners.visible_in(akn, t)) {
                            return Err(FALLBACK_SENTINEL.into());
                        }
                        return Err(format!("environment already contains '{}'", input.name_text(akn)));
                    }
                    let &ti = by_kname
                        .get(&akn)
                        .ok_or_else(|| format!("missing mutual inductive type '{}'", input.name_text(akn)))?;
                    remaining.remove(&akn);
                    pending.remove(&akn);
                    block_indices.push(ti);
                }
                let mut ctor_lists: Vec<Vec<usize>> = Vec::with_capacity(block_indices.len());
                for &ti in &block_indices {
                    let t = &consts[ti];
                    let ModKind::Induct { ctors, .. } = &t.kind else {
                        return Err(format!("expected inductive type for '{}'", input.name_text(tr.name(t.name))));
                    };
                    let mut cs = Vec::with_capacity(ctors.len());
                    for &cn in ctors {
                        let ckn = tr.name(cn);
                        let &cci = by_kname
                            .get(&ckn)
                            .ok_or_else(|| format!("missing constructor '{}'", input.name_text(ckn)))?;
                        cs.push(cci);
                    }
                    ctor_lists.push(cs);
                }
                // Replay dependencies of every type and constructor in the mutual block first.
                for (&ti, cs) in block_indices.iter().zip(&ctor_lists) {
                    for &u in &consts[ti].used_consts {
                        let dep_kn = tr.name(u);
                        if !mod_safe_names.contains(&dep_kn) {
                            if let Some(trans) = trans_imports
                                && !owners.visible_in(dep_kn, trans)
                            {
                                return Err(format!("unknown constant '{}'", input.name_text(dep_kn)));
                            }
                            continue;
                        }
                        replay_one(
                            dep_kn,
                            mod_idx,
                            consts,
                            tr,
                            input,
                            by_kname,
                            remaining,
                            pending,
                            mod_safe_names,
                            post,
                            owners,
                            trans_imports,
                            quot_declared,
                            eq_name,
                            is_fresh,
                        )?;
                    }
                    for &cci in cs {
                        for &u in &consts[cci].used_consts {
                            let dep_kn = tr.name(u);
                            if !mod_safe_names.contains(&dep_kn) {
                                if let Some(trans) = trans_imports
                                    && !owners.visible_in(dep_kn, trans)
                                {
                                    return Err(format!("unknown constant '{}'", input.name_text(dep_kn)));
                                }
                                continue;
                            }
                            replay_one(
                                dep_kn,
                                mod_idx,
                                consts,
                                tr,
                                input,
                                by_kname,
                                remaining,
                                pending,
                                mod_safe_names,
                                post,
                                owners,
                                trans_imports,
                                quot_declared,
                                eq_name,
                                is_fresh,
                            )?;
                        }
                    }
                }
                let mut types = Vec::with_capacity(block_indices.len());
                for (&ti, cs) in block_indices.iter().zip(ctor_lists) {
                    let t = &consts[ti];
                    let ModKind::Induct { nparams: np, nindices, all: tall, ctors: tctors, is_rec, reflexive, nnested } =
                        &t.kind
                    else {
                        unreachable!()
                    };
                    let signature = tr.make_sig(input, t);
                    let mut constructors = Vec::with_capacity(cs.len());
                    for cci in cs {
                        let cc = &consts[cci];
                        let ModKind::Ctor { nfields, .. } = &cc.kind else {
                            return Err(format!("expected constructor for '{}'", input.name_text(tr.name(cc.name))));
                        };
                        constructors.push(Constructor {
                            signature: tr.make_sig(input, cc),
                            fields: *nfields,
                            unsafe_: cc.unsafe_,
                        });
                    }
                    post.inducts.push(PostInduct {
                        name: signature.name,
                        lparams: signature.params.clone(),
                        ty: signature.ty,
                        unsafe_: t.unsafe_,
                        nparams: *np,
                        nindices: *nindices,
                        all: tall.iter().map(|&n| tr.name(n)).collect(),
                        ctors: tctors.iter().map(|&n| tr.name(n)).collect(),
                        is_rec: *is_rec,
                        reflexive: *reflexive,
                        nnested: *nnested,
                    });
                    types.push(Inductive { signature, indices: *nindices, constructors, unsafe_: t.unsafe_ });
                }
                input.declare(Declaration::Inductive(InductiveBlock { params: *nparams, types })).map_err(|e| e.to_string())
            }
            ModKind::Ctor { induct, cidx, nparams, nfields } => {
                let sig = tr.make_sig(input, c);
                post.ctors.push(PostCtor {
                    name: sig.name,
                    lparams: sig.params,
                    ty: sig.ty,
                    unsafe_: c.unsafe_,
                    induct: tr.name(*induct),
                    cidx: *cidx,
                    nparams: *nparams,
                    nfields: *nfields,
                });
                Ok(())
            }
            ModKind::Rec { all, nparams, nindices, nmotives, nminors, rules, k } => {
                let sig = tr.make_sig(input, c);
                let mut prules = Vec::with_capacity(rules.len());
                for r in rules {
                    prules.push(PostRecRule {
                        ctor: tr.name(r.ctor),
                        nfields: r.nfields,
                        rhs: tr.expr(input, r.rhs),
                    });
                }
                post.recs.push(PostRec {
                    name: sig.name,
                    lparams: sig.params,
                    ty: sig.ty,
                    unsafe_: c.unsafe_,
                    all: all.iter().map(|&n| tr.name(n)).collect(),
                    nparams: *nparams,
                    nindices: *nindices,
                    nmotives: *nmotives,
                    nminors: *nminors,
                    rules: prules,
                    k: *k,
                });
                Ok(())
            }
            ModKind::Quot(q) => {
                let sig = tr.make_sig(input, c);
                post.quots.push(PostQuot {
                    name: sig.name,
                    lparams: sig.params,
                    ty: sig.ty,
                    unsafe_: c.unsafe_,
                    kind: *q,
                });
                if mod_safe_names.contains(&eq_name) {
                    replay_one(
                        eq_name,
                        mod_idx,
                        consts,
                        tr,
                        input,
                        by_kname,
                        remaining,
                        pending,
                        mod_safe_names,
                        post,
                        owners,
                        trans_imports,
                        quot_declared,
                        eq_name,
                        is_fresh,
                    )?;
                }
                if !*quot_declared {
                    *quot_declared = true;
                    declare_canonical_quotient_k(input)?;
                }
                Ok(())
            }
        })();

        pending.remove(&kn);
        match res {
            Ok(()) => Ok(()),
            Err(e) if e == FALLBACK_SENTINEL => Err(e),
            Err(e) => Err(format!("while replaying declaration '{dname}':\n{e}")),
        }
    }

    for prelude_kn in [str_of_list, char_of_nat] {
        if by_kname.contains_key(&prelude_kn) {
            replay_one(
                prelude_kn,
                mod_idx,
                &dm.consts,
                &mut tr,
                input,
                &by_kname,
                &mut remaining,
                &mut pending,
                &mod_safe_names,
                post,
                owners,
                trans_imports,
                quot_declared,
                eq_name,
                is_fresh,
            )?;
        }
    }

    let order: Vec<kt::Name> = remaining.iter().copied().collect();
    for kn in order {
        replay_one(
            kn,
            mod_idx,
            &dm.consts,
            &mut tr,
            input,
            &by_kname,
            &mut remaining,
            &mut pending,
            &mod_safe_names,
            post,
            owners,
            trans_imports,
            quot_declared,
            eq_name,
            is_fresh,
        )?;
    }

    // Record this module's safe non-partial constants in `owners` for downstream closed-world checks.
    for c in &dm.consts {
        let is_partial = matches!(c.kind, ModKind::Def { partial: true, .. });
        if c.unsafe_ || is_partial {
            continue;
        }
        let kn = tr.name(c.name);
        let thm_all = match &c.kind {
            ModKind::Thm { all, .. } => Some(all.iter().map(|&n| tr.name(n)).collect()),
            _ => None,
        };
        owners.record(kn, mod_idx, thm_all);
    }

    Ok(())
}

/// Fast streaming `--fresh <module>`: returns `Ok(true)` if handled cleanly, `Ok(false)` to fall back to `Store` merge.
pub(super) fn replay_from_fresh_fast(loader: &mut ModuleLoader, root_mod: &str) -> Result<bool, String> {
    let topo = discover_topo(loader, &[root_mod.to_string()], true, false)?;
    let mut input = Input::new(kernel_threads());
    let string_n = input.str_name(0, "String");
    let str_of_list = input.str_name(string_n, "ofList");
    let char_n = input.str_name(0, "Char");
    let char_of_nat = input.str_name(char_n, "ofNat");
    let eq_name = input.str_name(0, "Eq");

    let mut post = PostChecks::default();
    let mut owners = FlatOwners::default();
    let mut quot_declared = false;

    let res = stream_topo(&topo, loader.release_core_ref(), |idx, dm| {
        feed_module_flat(
            idx as u32,
            &dm,
            &mut input,
            &mut post,
            &mut owners,
            None,
            &mut quot_declared,
            str_of_list,
            char_of_nat,
            eq_name,
            true,
        )
    });

    match res {
        Ok(()) => {}
        Err(e) if e == FALLBACK_SENTINEL => return Ok(false),
        Err(e) => return Err(e),
    }

    input.flush().map_err(|e| e.to_string())?;
    verify_post_checks(&mut input, &post)?;
    Ok(true)
}

/// Fast streaming default mode `[mods...]`: returns `Ok(true)` if handled cleanly on the flat path,
/// or `Ok(false)` to fall back to per-module views (e.g. non-theorem sibling collisions or `is_module` targets).
pub(super) fn replay_default_targets_fast(
    loader: &mut ModuleLoader,
    targets: &[String],
    verbose: bool,
    silent: bool,
) -> Result<bool, String> {
    let topo = discover_topo(loader, targets, false, true)?;
    let target_set: FxHashSet<&str> = targets.iter().map(String::as_str).collect();

    // If any target is a Lean `module` (`is_module = true`), fall back to per-module views when small
    // so unexposed import definitions stay strictly hidden from the target.
    let any_module_target = topo.iter().any(|n| target_set.contains(n.name.as_str()) && n.is_module);
    if any_module_target && topo.len() <= 256 {
        return Ok(false);
    }

    let n_mods = topo.len();
    let mod_index: FxHashMap<&str, u32> = topo.iter().enumerate().map(|(i, n)| (n.name.as_str(), i as u32)).collect();
    let mut mod_trans_imports: Vec<ModBitSet> = vec![ModBitSet::new(n_mods); n_mods];
    let mut mod_import_all_closure: Vec<ModBitSet> = vec![ModBitSet::new(n_mods); n_mods];
    for (idx, node) in topo.iter().enumerate() {
        let mut trans = ModBitSet::new(n_mods);
        let mut imp_all = ModBitSet::new(n_mods);
        for imp in &node.imports {
            let j = mod_index[imp.module.as_str()];
            trans.insert(j);
            trans.union_with(&mod_trans_imports[j as usize]);
            if imp.import_all {
                imp_all.insert(j);
                imp_all.union_with(&mod_import_all_closure[j as usize]);
            }
        }
        mod_trans_imports[idx] = trans;
        mod_import_all_closure[idx] = imp_all;
    }

    let mut input = Input::new(kernel_threads());
    let string_n = input.str_name(0, "String");
    let str_of_list = input.str_name(string_n, "ofList");
    let char_n = input.str_name(0, "Char");
    let char_of_nat = input.str_name(char_n, "ofNat");
    let eq_name = input.str_name(0, "Eq");

    let mut post = PostChecks::default();
    let mut owners = FlatOwners::default();
    let mut quot_declared = false;
    let total_imports = topo.iter().filter(|n| !target_set.contains(n.name.as_str())).count();
    let mut checked_imports = 0usize;
    let mut last_progress = Instant::now();
    let mut has_unexposed_for_module_target = false;

    let res = stream_topo(&topo, loader.release_core_ref(), |idx, dm| {
        let name = &topo[idx].name;
        let is_target = target_set.contains(name.as_str());
        if any_module_target && !dm.unexposed_defs.is_empty() {
            // Check if any `is_module` target imports `idx` without `import all`.
            for (ti, tn) in topo.iter().enumerate() {
                if target_set.contains(tn.name.as_str())
                    && tn.is_module
                    && mod_trans_imports[ti].contains(idx as u32)
                    && !mod_import_all_closure[ti].contains(idx as u32)
                {
                    has_unexposed_for_module_target = true;
                    break;
                }
            }
        }

        if is_target {
            if verbose {
                println_unless_silent(&format!("replaying {name}"), silent);
            }
        } else if verbose {
            eprintln!("leanchecker: rechecking import {name}");
        }

        let feed_res = feed_module_flat(
            idx as u32,
            &dm,
            &mut input,
            &mut post,
            &mut owners,
            Some(&mod_trans_imports[idx]),
            &mut quot_declared,
            str_of_list,
            char_of_nat,
            eq_name,
            false,
        );
        if let Err(e) = feed_res {
            if e != FALLBACK_SENTINEL && is_target {
                eprintln!("leanchecker found a problem in {name}");
            }
            return Err(e);
        }

        if !is_target {
            checked_imports += 1;
            if total_imports > 10 && last_progress.elapsed() >= Duration::from_secs(5) {
                eprintln!("leanchecker: checking imports ({checked_imports}/{total_imports})...");
                last_progress = Instant::now();
            }
        }
        Ok(())
    });

    match res {
        Ok(()) => {}
        Err(e) if e == FALLBACK_SENTINEL => return Ok(false),
        Err(e) => return Err(e),
    }

    if has_unexposed_for_module_target {
        return Ok(false);
    }

    if let Err(e) = input.flush().map_err(|e| e.to_string()) {
        if let Some(t) = targets.first() {
            eprintln!("leanchecker found a problem in {t}");
        }
        return Err(e);
    }
    if let Err(e) = verify_post_checks(&mut input, &post) {
        if let Some(t) = targets.first() {
            eprintln!("leanchecker found a problem in {t}");
        }
        return Err(e);
    }
    Ok(true)
}
