//! Per-module compiler metadata (`ExeMeta`) and verbatim Lean 4.37.0 symbol mangling for
//! standalone direct-LLVM executables (`#![forbid(unsafe_code)]`).
//!
//! Captures all compiler environment decisions that `Lean.IR.Decl` alone drops (`modPkgExt`,
//! `isModule`, ordered `Import` phases, `metaExt`, `builtinInitAttr` vs `regularInitAttr`,
//! `exportAttr`, `externAttr` including empty extern entries and inline patterns,
//! `implementedByAttr`, closed terms, and `main`'s return type), and hashes every field into
//! object cache keys.
#![forbid(unsafe_code)]

use lean_rt::images::Images;
use lean_rt::ir::{Ty, decode_head};
use lean_rt::name::to_string as name_string;
use lean_rt::obj::Ref;
use lean_rt::region::module_data;
use lean_rt::view::Str;
use lean_rt::views::{IrDecl, Name};
use rustc_hash::{FxHashMap, FxHashSet};
use std::fmt::Write;

// ============================================================================
// 1. Verbatim Lean 4.37.0 `Lean/Compiler/NameMangling.lean` & `ModPkgExt.lean`
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum InitPhase {
    All,
    Runtime,
    Comptime,
}

fn is_lower_hex_char(c: char) -> bool {
    c.is_ascii_digit() || ('a'..='f').contains(&c)
}

fn check_lower_hex(k: usize, s: &str) -> bool {
    let mut chars = s.chars();
    for _ in 0..k {
        let Some(c) = chars.next() else {
            return false;
        };
        if !is_lower_hex_char(c) {
            return false;
        }
    }
    true
}

fn check_disambiguation(mut s: &str) -> bool {
    loop {
        let mut chars = s.chars();
        let Some(b) = chars.next() else {
            return true;
        };
        let rest = chars.as_str();
        match b {
            '_' => s = rest,
            'x' => return check_lower_hex(2, rest),
            'u' => return check_lower_hex(4, rest),
            'U' => return check_lower_hex(8, rest),
            '0'..='9' => return true,
            _ => return false,
        }
    }
}

/// Port of `String.Internal.mangle` (`NameMangling.lean:28-46`).
pub fn mangle_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 4);
    for c in s.chars() {
        if c.is_ascii_alphabetic() || c.is_ascii_digit() {
            out.push(c);
        } else if c == '_' {
            out.push_str("__");
        } else {
            let n = c as u32;
            if n < 0x100 {
                let _ = write!(out, "_x{n:02x}");
            } else if n < 0x10000 {
                let _ = write!(out, "_u{n:04x}");
            } else {
                let _ = write!(out, "_U{n:08x}");
            }
        }
    }
    out
}

/// A parsed component of a Lean `Name`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NamePart<'a> {
    Str(&'a str),
    Num(u64),
}

/// Split a `to_string` dotted Lean name back into `NamePart`s (numeric components parsed as `Num`).
/// Note: for exact fidelity with `Name` values in compacted regions, prefer `mangle_lean_name`.
pub fn parse_dotted_name(dotted: &str) -> Vec<NamePart<'_>> {
    if dotted.is_empty() || dotted == "[anonymous]" {
        return Vec::new();
    }
    dotted
        .split('.')
        .map(|part| {
            if !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit()) {
                if let Ok(n) = part.parse::<u64>() {
                    return NamePart::Num(n);
                }
            }
            NamePart::Str(part)
        })
        .collect()
}

/// Port of `Name.mangleAux` (`NameMangling.lean:109-125`).
pub fn mangle_name_parts(parts: &[NamePart<'_>], pre: &str) -> String {
    let mut out = String::from(pre);
    for (idx, part) in parts.iter().enumerate() {
        match part {
            NamePart::Str(s) => {
                let m = mangle_str(s);
                if idx == 0 {
                    if check_disambiguation(&m) {
                        out.push_str("00");
                    }
                    out.push_str(&m);
                } else {
                    let prev_ends_underscore = matches!(
                        parts[idx - 1],
                        NamePart::Str(ps) if ps.ends_with('_')
                    );
                    if prev_ends_underscore || check_disambiguation(&m) {
                        out.push_str("_00");
                    } else {
                        out.push('_');
                    }
                    out.push_str(&m);
                }
            }
            NamePart::Num(n) => {
                if idx == 0 {
                    let _ = write!(out, "{n}_");
                } else {
                    let _ = write!(out, "_{n}_");
                }
            }
        }
    }
    out
}

pub fn mangle_name_str(dotted: &str, pre: &str) -> String {
    let parts = parse_dotted_name(dotted);
    mangle_name_parts(&parts, pre)
}

/// Port of `mkPackageSymbolPrefix` (`NameMangling.lean:168-169`).
pub fn mk_package_symbol_prefix(pkg: Option<&str>) -> String {
    match pkg {
        None => "l_".to_owned(),
        Some(p) => format!("lp_{}_", mangle_str(p)),
    }
}

/// Port of `mkModuleInitializationFunctionName` (`NameMangling.lean:155-166`).
pub fn mk_module_init_fn(module_name: &str, pkg: Option<&str>, phase: InitPhase) -> String {
    let phase_pre = match phase {
        InitPhase::All => "",
        InitPhase::Runtime => "runtime_",
        InitPhase::Comptime => "meta_",
    };
    let stem_pre = match pkg {
        None => String::new(),
        Some(p) => format!("{}_", mangle_str(p)),
    };
    format!("{phase_pre}initialize_{}", mangle_name_str(module_name, &stem_pre))
}

/// Port of `EmitC.toCName` (`EmitC.lean:243-250`) + `getSymbolStem` (`ModPkgExt.lean:64-69`).
pub fn to_c_name(decl_name: &str, export_sym: Option<&str>, pkg: Option<&str>) -> String {
    if let Some(sym) = export_sym {
        return sym.to_owned();
    }
    if decl_name == "main" {
        return "_lean_main".to_owned();
    }
    mangle_name_str(decl_name, &mk_package_symbol_prefix(pkg))
}

/// Port of `LCNF.isBoxedName` (`LCNF/Types.lean:359`).
pub fn is_boxed_name(name: &str) -> bool {
    name.ends_with("._boxed")
}

/// Whether `name` is a compiler-extracted closed term (`ExtractClosed`: `..._closed_<k>`).
/// True iff `name` is an extracted closed term (`_closed_N`, optionally followed by macro hygiene
/// `._@.<module>.<hash>._hygCtx._hyg.<k>` as generated inside `initialize` / `builtin_initialize`).
pub fn is_closed_term_name(name: &str) -> bool {
    let mut segs = name.split('.');
    while let Some(seg) = segs.next() {
        if let Some(rest) = seg.strip_prefix("_closed_") {
            if !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()) {
                return matches!(segs.next(), None | Some("_@"));
            }
        }
    }
    false
}

// ============================================================================
// 2. Complete Per-Module Compiler Metadata (`ExeMeta`) & Global `ExeWorld`
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExeImport {
    pub module: String,
    pub pkg: Option<String>,
    pub is_meta: bool,
    pub is_exported: bool,
    pub is_all: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExternEntryKind {
    Standard(String),
    Inline(String),
    Adhoc,
    Opaque,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InitEntry {
    pub decl: String,
    pub init_fn: Option<String>,
    pub is_builtin: bool,
}

#[derive(Clone, Debug)]
pub struct CExternSig {
    pub kind: ExternEntryKind,
    pub params: Vec<Ty>,
    pub ret: Ty,
}

/// Global compiler decisions shared across all modules of an executable build.
#[derive(Clone, Debug, Default)]
pub struct ExeWorld {
    /// Total IR parameter arity of every known declaration (for `Pap` emission).
    pub arities: FxHashMap<String, usize>,
    /// Exact IR `(params, ret)` signature of every known declaration (for void/erased filtering).
    pub decl_sigs: FxHashMap<String, (Vec<Ty>, Ty)>,
    /// Owning package (`modPkgExt`) of every known declaration (for `getSymbolStem`).
    pub decl_pkg: FxHashMap<String, Option<String>>,
    /// Owning module name of every known declaration (for stock core archive dispatch).
    pub decl_module: FxHashMap<String, String>,
    /// `@[export]` C symbol of every exported declaration across all modules.
    pub decl_export: FxHashMap<String, String>,
    /// Lean names of declarations backed by C extern entries (including empty/inline externs).
    pub c_externs: FxHashMap<String, CExternSig>,
    /// `@[implemented_by]` redirections (`decl -> impl_decl`).
    pub implemented_by: FxHashMap<String, String>,
    /// All known nullary declarations (`params.isEmpty()`) and their IR return type.
    pub nullary_types: FxHashMap<String, Ty>,
    /// Set of declarations that are compiler-extracted closed terms (lazy once cells).
    pub closed_terms: FxHashSet<String>,
    /// Package of every known module (`modPkgExt`).
    pub module_pkgs: FxHashMap<String, Option<String>>,
    /// Whether each known module uses the module system (`ModuleData.isModule`).
    pub module_is_module: FxHashMap<String, bool>,
    /// Modules supplied by stock prebuilt core archives (`libInit.a`/`libStd.a`/`libLean.a`/`libLake.a`),
    /// called via stock C ABI (`ccc` + `zeroext`) instead of internal `@t_*` entries.
    pub stock_core_modules: FxHashSet<String>,
    /// Whether the executable is linked with `-rdynamic` for `supportInterpreter`, requiring public
    /// stock-named `ccc` entries on every non-private declaration.
    pub support_interpreter: bool,
}

impl ExeWorld {
    /// Compute the canonical C-ABI symbol name (`EmitC.toCName`) for `decl_name`.
    pub fn c_name(&self, decl_name: &str) -> String {
        let export = self.decl_export.get(decl_name).map(String::as_str);
        let pkg = self.decl_pkg.get(decl_name).and_then(|p| p.as_deref());
        to_c_name(decl_name, export, pkg)
    }

    /// Whether `decl_name` is defined in a module linked from stock's prebuilt core archives.
    pub fn is_stock_core_decl(&self, decl_name: &str) -> bool {
        self.decl_module
            .get(decl_name)
            .is_some_and(|m| self.stock_core_modules.contains(m))
    }

    /// Hash world-level ABI decisions referenced by a module into its object cache key.
    pub fn hash_global_abi(&self, h: &mut blake3::Hasher) {
        h.update(&[self.support_interpreter as u8]);
        let mut stock_mods: Vec<&str> = self.stock_core_modules.iter().map(String::as_str).collect();
        stock_mods.sort_unstable();
        h.update(&(stock_mods.len() as u64).to_le_bytes());
        for m in stock_mods {
            h.update(m.as_bytes()).update(b"\0");
        }
        let mut exports: Vec<(&str, &str)> = self
            .decl_export
            .iter()
            .map(|(k, v)| (k.as_str(), v.as_str()))
            .collect();
        exports.sort_unstable();
        h.update(&(exports.len() as u64).to_le_bytes());
        for (k, v) in exports {
            h.update(k.as_bytes()).update(b"\0").update(v.as_bytes()).update(b"\0");
        }
        let mut imps: Vec<(&str, &str)> = self
            .implemented_by
            .iter()
            .map(|(k, v)| (k.as_str(), v.as_str()))
            .collect();
        imps.sort_unstable();
        h.update(&(imps.len() as u64).to_le_bytes());
        for (k, v) in imps {
            h.update(k.as_bytes()).update(b"\0").update(v.as_bytes()).update(b"\0");
        }
    }
}

/// Complete per-module metadata record required to emit standalone LLVM IR matching stock `EmitC`.
pub struct ExeModuleInfo<'a> {
    pub module_name: String,
    pub pkg: Option<String>,
    pub is_module: bool,
    pub uses_lean_pkg: bool,
    /// Direct imports in header order, with phase flags and package IDs.
    pub imports: Vec<ExeImport>,
    /// All IR declarations of this module in declaration order.
    pub decls: Vec<Ref<'a, IrDecl>>,
    /// Declarations tagged with `Lean.metaExt` (`isMarkedMeta`).
    pub meta_decls: FxHashSet<String>,
    /// Ordered `builtinInitAttr` and `regularInitAttr` entries.
    pub inits: Vec<InitEntry>,
    /// `@[export]` entries `(lean_decl_name, c_export_symbol)` in this module.
    pub exports: Vec<(String, String)>,
    /// Local declarations that are compiler-extracted closed terms (lazy once cells).
    pub closed_terms: FxHashSet<String>,
    /// If this module defines `main`: `(arity, returns_uint32)` where `arity` is 1 or 2.
    pub main_info: Option<(u32, bool)>,
    /// Fingerprint of the source `.ir` + `.olean` parts backing this module.
    pub fingerprint: [u8; 32],
}

impl ExeModuleInfo<'_> {
    /// Hash every metadata decision of this module into the object cache key.
    pub fn hash_meta(&self, h: &mut blake3::Hasher) {
        h.update(self.module_name.as_bytes()).update(b"\0");
        if let Some(pkg) = &self.pkg {
            h.update(&[1]).update(pkg.as_bytes()).update(b"\0");
        } else {
            h.update(&[0]);
        }
        h.update(&[self.is_module as u8, self.uses_lean_pkg as u8]);
        h.update(&self.fingerprint);
        h.update(&(self.imports.len() as u64).to_le_bytes());
        for imp in &self.imports {
            h.update(imp.module.as_bytes()).update(b"\0");
            if let Some(p) = &imp.pkg {
                h.update(&[1]).update(p.as_bytes()).update(b"\0");
            } else {
                h.update(&[0]);
            }
            h.update(&[imp.is_meta as u8, imp.is_exported as u8, imp.is_all as u8]);
        }
        let mut metas: Vec<&str> = self.meta_decls.iter().map(String::as_str).collect();
        metas.sort_unstable();
        h.update(&(metas.len() as u64).to_le_bytes());
        for m in metas {
            h.update(m.as_bytes()).update(b"\0");
        }
        h.update(&(self.inits.len() as u64).to_le_bytes());
        for init in &self.inits {
            h.update(init.decl.as_bytes()).update(b"\0");
            if let Some(f) = &init.init_fn {
                h.update(&[1]).update(f.as_bytes()).update(b"\0");
            } else {
                h.update(&[0]);
            }
            h.update(&[init.is_builtin as u8]);
        }
        h.update(&(self.exports.len() as u64).to_le_bytes());
        for (d, s) in &self.exports {
            h.update(d.as_bytes()).update(b"\0").update(s.as_bytes()).update(b"\0");
        }
        let mut closed: Vec<&str> = self.closed_terms.iter().map(String::as_str).collect();
        closed.sort_unstable();
        h.update(&(closed.len() as u64).to_le_bytes());
        for c in closed {
            h.update(c.as_bytes()).update(b"\0");
        }
        match self.main_info {
            None => h.update(&[0]),
            Some((arity, ret_u32)) => h.update(&[1, arity as u8, ret_u32 as u8]),
        };
    }
}

// ============================================================================
// 3. Environment Extension Extraction from `lean_rt::images::Images`
// ============================================================================

/// Read `Lean.modPkgExt` (`Array (Option String)`) from a `ModuleData` root.
pub fn read_mod_pkg(root: Ref<'_>) -> Option<String> {
    let es = Images::entries(root, "Lean.modPkgExt")?;
    if es.array_size() == 0 {
        return None;
    }
    let opt = es.array_get(0);
    if opt.is_scalar() || opt.tag() == 0 {
        return None;
    }
    let s = opt.field(0);
    let Ok(st) = s.downcast::<Str>() else {
        return None;
    };
    let text = st.as_str();
    (!text.is_empty()).then(|| text.to_owned())
}

/// Read `ModuleData.isModule` (scalar byte 0 after the 7 object fields of `ModuleData`).
pub fn read_is_module(root: Ref<'_>) -> bool {
    root.scalars().first().copied().unwrap_or(0) != 0
}

/// Read `ModuleData.imports` preserving header order and `importAll`/`isExported`/`isMeta` flags.
pub fn read_imports(
    root: Ref<'_>,
    known: &FxHashSet<String>,
    module_pkgs: &FxHashMap<String, Option<String>>,
) -> Vec<ExeImport> {
    let imps = root.field(module_data::IMPORTS);
    let mut out = Vec::new();
    let mut seen = FxHashSet::default();
    for i in 0..imps.array_size() {
        let imp = imps.array_get(i);
        let Ok(n) = imp.field(0).downcast::<Name>() else {
            continue;
        };
        let module = name_string(n);
        if !known.contains(&module) {
            continue;
        }
        let sc = imp.scalars();
        let import_all = sc.first().copied().unwrap_or(0) != 0;
        let is_exported = sc.get(1).copied().unwrap_or(1) != 0;
        let is_meta = sc.get(2).copied().unwrap_or(0) != 0;
        if seen.insert((module.clone(), is_meta)) {
            let pkg = module_pkgs.get(&module).and_then(|p| p.clone());
            out.push(ExeImport {
                module,
                pkg,
                is_meta,
                is_exported,
                is_all: import_all,
            });
        }
    }
    out
}

pub fn read_init_attr(root: Ref<'_>, ext: &str, is_builtin: bool, out: &mut Vec<InitEntry>) {
    let Some(es) = Images::entries(root, ext) else {
        return;
    };
    for i in 0..es.array_size() {
        let entry = es.array_get(i);
        let Ok(decl) = entry.field(0).downcast::<Name>() else {
            continue;
        };
        let init_val = entry.field(1);
        let init_opt = if init_val.is_scalar() {
            None
        } else {
            init_val
                .downcast::<Name>()
                .ok()
                .map(name_string)
                .filter(|s| !s.is_empty() && s != "[anonymous]")
        };
        out.push(InitEntry {
            decl: name_string(decl),
            init_fn: init_opt,
            is_builtin,
        });
    }
}

pub fn read_export_attr(root: Ref<'_>) -> Vec<(String, String)> {
    let Some(es) = Images::entries(root, "Lean.exportAttr") else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for i in 0..es.array_size() {
        let entry = es.array_get(i);
        if let (Ok(decl), Ok(sym)) = (
            entry.field(0).downcast::<Name>(),
            entry.field(1).downcast::<Name>(),
        ) {
            out.push((name_string(decl), name_string(sym)));
        }
    }
    out
}

pub fn read_meta_ext(root: Ref<'_>, out: &mut FxHashSet<String>) {
    // Match `EmitC.lean:1051` (`isMarkedMeta`): ONLY `metaExt` (never `declMetaExt`, which is a
    // superset containing runtime declarations transitively used by `meta` code).
    for ext_name in [
        "_private.Lean.Compiler.MetaAttr.0.Lean.metaExt",
        "Lean.metaExt",
    ] {
        let Some(es) = Images::entries(root, ext_name) else {
            continue;
        };
        for i in 0..es.array_size() {
            let entry = es.array_get(i);
            if let Ok(n) = entry.downcast::<Name>() {
                out.insert(name_string(n));
            }
        }
    }
}

pub fn read_implemented_by(root: Ref<'_>, out: &mut FxHashMap<String, String>) {
    let Some(es) = Images::entries(root, "Lean.implementedByAttr") else {
        return;
    };
    for i in 0..es.array_size() {
        let entry = es.array_get(i);
        if let (Ok(decl), Ok(imp)) = (
            entry.field(0).downcast::<Name>(),
            entry.field(1).downcast::<Name>(),
        ) {
            out.insert(name_string(decl), name_string(imp));
        }
    }
}

/// Decode `Lean.ExternAttrData` from `Lean.externAttr` entries (`(declName, { entries : List ExternEntry })`),
/// picking the C backend entry (`backend == `c` or `all`), matching `getExternEntryFor · `c`.
pub fn read_extern_attr(root: Ref<'_>, out: &mut FxHashMap<String, ExternEntryKind>) {
    let Some(es) = Images::entries(root, "Lean.externAttr") else {
        return;
    };
    for i in 0..es.array_size() {
        let entry = es.array_get(i);
        let Ok(decl_n) = entry.field(0).downcast::<Name>() else {
            continue;
        };
        let data = entry.field(1);
        // `ExternAttrData` is a 1-field structure (unboxed to `List ExternEntry`).
        let mut list = data;
        let mut best: Option<ExternEntryKind> = None;
        while !list.is_scalar() && list.tag() == 1 {
            let item = list.field(0);
            list = list.field(1);
            if item.is_scalar() {
                // Tag 3 = `ExternEntry.opaque` (0 fields)
                if item.unbox() == 3 && best.is_none() {
                    best = Some(ExternEntryKind::Opaque);
                }
                continue;
            }
            match item.tag() {
                0 => {
                    // adhoc (backend : Name)
                    if let Ok(b) = item.field(0).downcast::<Name>() {
                        let bs = name_string(b);
                        if bs == "c" || (bs == "all" && best.is_none()) {
                            best = Some(ExternEntryKind::Adhoc);
                        }
                    }
                }
                1 => {
                    // inline (backend : Name) (pattern : String)
                    if let (Ok(b), Ok(pat)) = (
                        item.field(0).downcast::<Name>(),
                        item.field(1).downcast::<Str>(),
                    ) {
                        let bs = name_string(b);
                        if bs == "c" || (bs == "all" && best.is_none()) {
                            best = Some(ExternEntryKind::Inline(pat.as_str().to_owned()));
                        }
                    }
                }
                2 => {
                    // standard (backend : Name) (fn : String)
                    if let (Ok(b), Ok(fn_s)) = (
                        item.field(0).downcast::<Name>(),
                        item.field(1).downcast::<Str>(),
                    ) {
                        let bs = name_string(b);
                        if bs == "c" || (bs == "all" && best.is_none()) {
                            best = Some(ExternEntryKind::Standard(fn_s.as_str().to_owned()));
                        }
                    }
                }
                _ => {}
            }
        }
        if let Some(kind) = best {
            out.insert(name_string(decl_n), kind);
        } else {
            // Empty extern entries (`IR/ToIR.lean:198-205`): record as `Adhoc`.
            out.insert(name_string(decl_n), ExternEntryKind::Adhoc);
        }
    }
}

/// Detect whether `main` in the root module returns `IO UInt32`.
pub fn main_returns_uint32(images: &Images, mod_idx: usize) -> bool {
    let Ok(parts) = images.olean(mod_idx) else {
        return false;
    };
    for part in parts {
        let root = part.root();
        let names = root.field(module_data::CONST_NAMES);
        let consts = root.field(module_data::CONSTANTS);
        let n = names.array_size().min(consts.array_size());
        for i in 0..n {
            if let Ok(nm) = names.array_get(i).downcast::<Name>()
                && name_string(nm) == "main"
            {
                let ci = consts.array_get(i);
                let Some(ci_fields) = ci.ctor_fields() else {
                    return false;
                };
                let Some(val) = ci_fields.first() else {
                    return false;
                };
                let Some(val_fields) = val.ctor_fields() else {
                    return false;
                };
                let Some(cval) = val_fields.first() else {
                    return false;
                };
                let Some(cval_fields) = cval.ctor_fields() else {
                    return false;
                };
                if cval_fields.len() < 3 {
                    return false;
                }
                let mut ty = cval_fields[2];
                while !ty.is_scalar() && ty.tag() == 7 {
                    ty = ty.field(2);
                }
                if !ty.is_scalar() && ty.tag() == 5 {
                    let arg = ty.field(1);
                    if !arg.is_scalar()
                        && arg.tag() == 4
                        && let Ok(an) = arg.field(0).downcast::<Name>()
                    {
                        return name_string(an) == "UInt32";
                    }
                }
                return false;
            }
        }
    }
    false
}

/// Extern C symbols that belong to runtime module/dynlib loading or the internal LLVM codegen
/// backend (never provided in standalone executables so strict linking routes real callers to
/// `leap-launch`).
pub fn is_loader_or_llvm_extern(c_sym: &str) -> bool {
    matches!(
        c_sym,
        "lean_dynlib_get"
            | "lean_dynlib_load"
            | "lean_dynlib_symbol_run_as_init"
            | "lean_load_dynlib"
            | "lean_load_plugin"
            | "lean_eval_main"
            | "lean_run_init"
            | "lean_run_mod_init_core"
            | "lean_compacted_region_free"
            | "lean_compacted_region_read"
            | "lean_compacted_region_save"
            | "lean_init_llvm"
            | "lean_emit_llvm"
            | "llvm_count_params"
            | "llvm_get_param"
            | "llvm_is_declaration"
    ) || c_sym.starts_with("lean_llvm_")
}

/// Extern C symbols provided directly by `libleap_exe_lean.a` (excluded from `leap_exe_prim`
/// dispatch so `libLean.a` / `libLake.a` call the direct C-ABI symbols instead).
pub fn is_lean_exe_c_extern(c_sym: &str) -> bool {
    matches!(
        c_sym,
        "lean_eval_const"
            | "lean_profileit"
            | "lean_display_cumulative_profiling_times"
            | "lean_mark_non_native_module"
            | "lean_internal_get_believer_trust_level"
            | "lean_internal_get_default_verbose"
            | "lean_internal_get_option_overrides"
            | "lean_get_linker_flags"
            | "lean_get_internal_linker_flags"
            | "lean_get_leanc_extra_flags"
            | "lean_get_leanc_internal_flags"
    )
}

/// Extract the full `ExeWorld` and ordered `Vec<ExeModuleInfo>` from loaded `Images`.
pub fn extract_exe_program<'a>(
    images: &'a Images,
    root_mod: &str,
    force_ret_u32: Option<bool>,
) -> (ExeWorld, Vec<ExeModuleInfo<'a>>) {
    let mut world = ExeWorld::default();
    let mut known_modules: FxHashSet<String> = FxHashSet::default();
    let mut all_extern_attrs: FxHashMap<String, ExternEntryKind> = FxHashMap::default();

    // Pass 1: discover modules, packages, `isModule`, exports, extern attrs, implemented_by, IR heads.
    for (idx, m) in images.modules().iter().enumerate() {
        let mname = name_string(images.module_name(idx));
        known_modules.insert(mname.clone());

        let mut pkg = read_mod_pkg(m.ir.root());
        let mut is_mod = read_is_module(m.ir.root());
        let mut scan_root = |root: Ref<'_>| {
            if pkg.is_none() {
                pkg = read_mod_pkg(root);
            }
            if !is_mod {
                is_mod = read_is_module(root);
            }
            for (d, s) in read_export_attr(root) {
                world.decl_export.insert(d, s);
            }
            read_extern_attr(root, &mut all_extern_attrs);
            read_implemented_by(root, &mut world.implemented_by);
        };
        scan_root(m.ir.root());
        if let Ok(parts) = images.olean(idx) {
            for part in parts {
                scan_root(part.root());
            }
        }
        world.module_pkgs.insert(mname.clone(), pkg.clone());
        world.module_is_module.insert(mname.clone(), is_mod);

        if let Some(arr) = Images::ir_decls(m) {
            for d in arr.iter() {
                let head = decode_head(d);
                let fname = name_string(head.name());
                let ptys: Vec<Ty> = head.params.iter().map(|p| p.ty).collect();
                world.arities.insert(fname.clone(), ptys.len());
                world.decl_sigs.insert(fname.clone(), (ptys.clone(), head.ret));
                world.decl_pkg.insert(fname.clone(), pkg.clone());
                world.decl_module.insert(fname.clone(), mname.clone());
                if ptys.is_empty() {
                    world.nullary_types.insert(fname.clone(), head.ret);
                    if is_closed_term_name(&fname) {
                        world.closed_terms.insert(fname.clone());
                    }
                }
                if let Some(syms) = head.ext {
                    let sym_opt = syms.into_iter().next();
                    let kind = match (all_extern_attrs.get(&fname).cloned(), sym_opt) {
                        (Some(ExternEntryKind::Adhoc), Some(c_sym)) => ExternEntryKind::Standard(c_sym),
                        (Some(k), _) => k,
                        (None, Some(c_sym)) => ExternEntryKind::Standard(c_sym),
                        (None, None) => ExternEntryKind::Adhoc,
                    };
                    world.c_externs.insert(
                        fname,
                        CExternSig {
                            kind,
                            params: ptys,
                            ret: head.ret,
                        },
                    );
                }
            }
        }
    }

    // Reconcile extern attrs that had empty entries (`IR/ToIR.lean:198-205`) and were omitted from IR.
    for (fname, kind) in &all_extern_attrs {
        if !world.c_externs.contains_key(fname) {
            let (ptys, ret) = world
                .decl_sigs
                .get(fname)
                .cloned()
                .unwrap_or_else(|| (Vec::new(), Ty::Object));
            world.c_externs.insert(
                fname.clone(),
                CExternSig {
                    kind: kind.clone(),
                    params: ptys,
                    ret,
                },
            );
        }
    }

    // Pass 2: assemble complete per-module `ExeModuleInfo` records.
    let mut infos = Vec::with_capacity(images.modules().len());
    let mut mod_uses_lean: FxHashMap<String, bool> = FxHashMap::default();
    for (idx, m) in images.modules().iter().enumerate() {
        let mname = name_string(images.module_name(idx));
        let pkg = world.module_pkgs.get(&mname).and_then(|p| p.clone());
        let is_module = world.module_is_module.get(&mname).copied().unwrap_or(false);
        let decls: Vec<Ref<'a, IrDecl>> = Images::ir_decls(m)
            .map(|a| a.iter().collect())
            .unwrap_or_default();

        // Merge imports across all `.olean` parts (`.olean`, `.olean.server`, `.olean.private`,
        // where private `import`s live under the Lean 4 module system) and `.ir`, preserving order
        // and keeping runtime (`is_meta == false`) precedence when a module appears in both phases.
        let mut imports: Vec<ExeImport> = Vec::new();
        let mut imp_idx: FxHashMap<String, usize> = FxHashMap::default();
        let mut merge_imports = |root: Ref<'_>| {
            for imp in read_imports(root, &known_modules, &world.module_pkgs) {
                if let Some(&pos) = imp_idx.get(&imp.module) {
                    if !imp.is_meta {
                        imports[pos].is_meta = false;
                    }
                    imports[pos].is_exported |= imp.is_exported;
                    imports[pos].is_all |= imp.is_all;
                } else {
                    imp_idx.insert(imp.module.clone(), imports.len());
                    imports.push(imp);
                }
            }
        };
        if let Ok(parts) = images.olean(idx) {
            for part in parts {
                merge_imports(part.root());
            }
        }
        merge_imports(m.ir.root());

        let uses_lean_pkg = imports.iter().any(|imp| {
            imp.module == "Lean"
                || imp.module.starts_with("Lean.")
                || mod_uses_lean.get(&imp.module).copied().unwrap_or(false)
        });
        mod_uses_lean.insert(mname.clone(), uses_lean_pkg);

        let mut inits = Vec::new();
        let mut seen_inits = FxHashSet::default();
        let mut exports = Vec::new();
        let mut seen_exports = FxHashSet::default();
        let mut meta_decls = FxHashSet::default();
        let mut collect = |root: Ref<'_>| {
            let mut tmp = Vec::new();
            read_init_attr(root, "Lean.builtinInitAttr", true, &mut tmp);
            read_init_attr(root, "Lean.regularInitAttr", false, &mut tmp);
            for item in tmp {
                if seen_inits.insert((item.decl.clone(), item.init_fn.clone(), item.is_builtin)) {
                    inits.push(item);
                }
            }
            for item in read_export_attr(root) {
                if seen_exports.insert(item.clone()) {
                    exports.push(item);
                }
            }
            read_meta_ext(root, &mut meta_decls);
        };
        collect(m.ir.root());
        if let Ok(parts) = images.olean(idx) {
            for part in parts {
                collect(part.root());
            }
        }

        let mut closed_terms = FxHashSet::default();
        for &d in &decls {
            let head = decode_head(d);
            if head.ext.is_none() && head.params.is_empty() {
                let fname = name_string(head.name());
                if is_closed_term_name(&fname) {
                    closed_terms.insert(fname);
                }
            }
        }

        let main_info = if mname == root_mod {
            let main_arity = decls
                .iter()
                .find_map(|&d| {
                    let h = decode_head(d);
                    (h.ext.is_none() && name_string(h.name()) == "main").then_some(h.params.len() as u32)
                })
                .expect("root module must define `main`");
            let ret_u32 = force_ret_u32.unwrap_or_else(|| main_returns_uint32(images, idx));
            Some((main_arity, ret_u32))
        } else {
            None
        };

        let mut fp = blake3::Hasher::new();
        fp.update(&m.ir.fingerprint);
        if let Ok(parts) = images.olean(idx) {
            for part in parts {
                fp.update(&part.fingerprint);
            }
        }

        infos.push(ExeModuleInfo {
            module_name: mname,
            pkg,
            is_module,
            uses_lean_pkg,
            imports,
            decls,
            meta_decls,
            inits,
            exports,
            closed_terms,
            main_info,
            fingerprint: *fp.finalize().as_bytes(),
        });
    }

    (world, infos)
}

/// Discover all `@[export]` C-symbol providers (`c_sym -> module_name`) and builtin-parser
/// provider modules (modules outside `Lean.Parser.*` that declare `@[builtin_*_parser]` inits)
/// across a loaded `Images` closure (e.g. `Lean` + `Lake`).
pub fn scan_toolchain_providers(images: &Images) -> (FxHashMap<String, String>, Vec<String>) {
    let mut export_providers: FxHashMap<String, String> = FxHashMap::default();
    let mut parser_providers: Vec<String> = Vec::new();
    let mut seen_parser: FxHashSet<String> = FxHashSet::default();
    for (idx, m) in images.modules().iter().enumerate() {
        let mname = name_string(images.module_name(idx));
        let mut inits = Vec::new();
        let mut scan_root = |root: Ref<'_>| {
            for (_decl, sym) in read_export_attr(root) {
                export_providers.entry(sym).or_insert_with(|| mname.clone());
            }
            read_init_attr(root, "Lean.builtinInitAttr", true, &mut inits);
            if mname.starts_with("Lean.")
                && !mname.starts_with("Lean.Parser")
                && (Images::entries(root, "Lean.Parser.builtinCommandParserAttr").is_some()
                    || Images::entries(root, "Lean.Parser.builtinTacticParserAttr").is_some()
                    || Images::entries(root, "Lean.Parser.builtinTermParserAttr").is_some()
                    || Images::entries(root, "Lean.Parser.builtinAttrParserAttr").is_some()
                    || Images::entries(root, "Lean.Parser.builtinPrioParserAttr").is_some()
                    || Images::entries(root, "Lean.Parser.builtinPrecParserAttr").is_some())
                && seen_parser.insert(mname.clone())
            {
                parser_providers.push(mname.clone());
            }
        };
        scan_root(m.ir.root());
        if let Ok(parts) = images.olean(idx) {
            for part in parts {
                scan_root(part.root());
            }
        }
        if mname.starts_with("Lean.")
            && !mname.starts_with("Lean.Parser")
            && inits.iter().any(|e| {
                e.init_fn.as_deref().is_some_and(|f| f.contains("Parser") || f.contains("parser"))
                    || e.decl.contains("builtin_command_parser")
                    || e.decl.contains("builtin_tactic_parser")
                    || e.decl.contains("builtin_term_parser")
            })
            && seen_parser.insert(mname.clone())
        {
            parser_providers.push(mname);
        }
    }
    parser_providers.sort();
    (export_providers, parser_providers)
}

/// Return all C extern symbol names referenced by modules in `images` that are not yet provided
/// by an `@[export]` inside `images`.
pub fn unresolved_c_extern_symbols(images: &Images) -> Vec<String> {
    let mut exported: FxHashSet<String> = FxHashSet::default();
    let mut externs: FxHashMap<String, ExternEntryKind> = FxHashMap::default();
    let mut needed: FxHashSet<String> = FxHashSet::default();
    for (idx, m) in images.modules().iter().enumerate() {
        let mut scan_root = |root: Ref<'_>| {
            for (_d, s) in read_export_attr(root) {
                exported.insert(s);
            }
            read_extern_attr(root, &mut externs);
        };
        scan_root(m.ir.root());
        if let Ok(parts) = images.olean(idx) {
            for part in parts {
                scan_root(part.root());
            }
        }
        if let Some(arr) = Images::ir_decls(m) {
            for d in arr.iter() {
                let head = decode_head(d);
                if let Some(syms) = head.ext {
                    for s in syms {
                        needed.insert(s);
                    }
                }
            }
        }
    }
    for kind in externs.values() {
        if let ExternEntryKind::Standard(sym) = kind {
            needed.insert(sym.clone());
        }
    }
    let mut missing: Vec<String> = needed
        .into_iter()
        .filter(|s| !exported.contains(s))
        .collect();
    missing.sort();
    missing
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stock_name_mangling_matches_lean_4_37() {
        assert_eq!(mangle_str("foo_bar"), "foo__bar");
        assert_eq!(mangle_str("foo'"), "foo_x27");
        assert_eq!(mangle_name_str("Init.Prelude", "initialize_"), "initialize_Init_Prelude");
        assert_eq!(
            mk_module_init_fn("Cedar.Main", Some("cedar"), InitPhase::All),
            "initialize_cedar_Cedar_Main"
        );
        assert_eq!(
            mk_module_init_fn("Cedar.Main", Some("cedar"), InitPhase::Runtime),
            "runtime_initialize_cedar_Cedar_Main"
        );
        assert_eq!(
            mk_module_init_fn("Cedar.Main", Some("cedar"), InitPhase::Comptime),
            "meta_initialize_cedar_Cedar_Main"
        );
        assert_eq!(
            to_c_name("main", None, None),
            "_lean_main"
        );
        assert_eq!(
            to_c_name("Foo.bar", Some("my_c_export"), Some("pkg")),
            "my_c_export"
        );
        assert_eq!(
            to_c_name("Foo.bar", None, Some("my_pkg")),
            "lp_my__pkg_Foo_bar"
        );
        assert_eq!(
            to_c_name("Foo._boxed", None, None),
            "l_Foo___boxed"
        );
        assert_eq!(
            mangle_name_str("_private.Init.0.foo", "l_"),
            "l___private_Init_0__foo"
        );
    }
}
