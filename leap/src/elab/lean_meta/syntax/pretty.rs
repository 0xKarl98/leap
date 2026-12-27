//! Native overrides for `Lean.PrettyPrinter.{ppCategory, parenthesizeCategory, formatCategory}`
//! delegating to `crate::pretty::{sanitize, parenthesizer, formatter}` via the live `ParserFrontend`,
//! falling back to Lean whenever custom attributes, tracing, `pp.oneline`, or non-standard parser states apply.
#![forbid(unsafe_code)]
use super::super::{MetaHost, env, keyed_decls, lend::Lend, options};
use super::{info_of, lean_name_ref, native_name_ref, synth_pos_to_lean, to_lean_owned};
use crate::core::Core;
use crate::elab::{PrettyMode, PrettyOpts, PrettyOut};
use crate::name::Name;
use crate::parse::stx::{IdentRaw, Info, Stx};
use crate::pretty::format::{DEF_INDENT, Flatten, Format};
use crate::syntax::Pre;
use lean_rt::containers::Int;
use lean_rt::interp::{R, Rt, Trap};
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::view::{List, Nat, StRef, Str};
use lean_rt::views::{self as lean, KeyedAttributeEntry, KeyedDeclsAttribute, PreresolvedView, ScopedStateStack, SourceInfoView, SyntaxView};
use rustc_hash::FxHashMap;

type H<C> = MetaHost<C>;

struct PpOptionKeys {
    pp_sanitize_names: Obj<lean::Name>,
    pp_parens: Obj<lean::Name>,
    pp_unicode: Obj<lean::Name>,
    pp_oneline: Obj<lean::Name>,
    format_indent: Obj<lean::Name>,
    trace_pp: Obj<lean::Name>,
    trace_par: Obj<lean::Name>,
    trace_par_bt: Obj<lean::Name>,
    trace_par_in: Obj<lean::Name>,
    trace_fmt: Obj<lean::Name>,
    trace_fmt_bt: Obj<lean::Name>,
    trace_fmt_in: Obj<lean::Name>,
}

fn opt_name(parts: &[&str]) -> Obj<lean::Name> {
    let mut n = lean_rt::name::anonymous().to_owned();
    for p in parts {
        n = lean_rt::name::mk_str(n, p);
    }
    n
}

thread_local! {
    static PP_OPT_KEYS: PpOptionKeys = PpOptionKeys {
        pp_sanitize_names: opt_name(&["pp", "sanitizeNames"]),
        pp_parens: opt_name(&["pp", "parens"]),
        pp_unicode: opt_name(&["pp", "unicode"]),
        pp_oneline: opt_name(&["pp", "oneline"]),
        format_indent: opt_name(&["format", "indent"]),
        trace_pp: opt_name(&["trace", "PrettyPrinter"]),
        trace_par: opt_name(&["trace", "PrettyPrinter", "parenthesize"]),
        trace_par_bt: opt_name(&["trace", "PrettyPrinter", "parenthesize", "backtrack"]),
        trace_par_in: opt_name(&["trace", "PrettyPrinter", "parenthesize", "input"]),
        trace_fmt: opt_name(&["trace", "PrettyPrinter", "format"]),
        trace_fmt_bt: opt_name(&["trace", "PrettyPrinter", "format", "backtrack"]),
        trace_fmt_in: opt_name(&["trace", "PrettyPrinter", "format", "input"]),
    };
}

/// Cached `KeyedDeclsAttribute` persistent-extension handles and per-state-address allow-list decisions.
#[derive(Default)]
pub(in crate::elab::lean_meta) struct PrettyAttrCache {
    cat_par_pext: Option<Obj>,
    par_pext: Option<Obj>,
    fmt_pext: Option<Obj>,
    par_state_addr: usize,
    par_allowed: FxHashMap<Name, bool>,
    fmt_state_addr: usize,
    fmt_allowed: FxHashMap<Name, bool>,
}

impl PrettyAttrCache {
    pub(in crate::elab::lean_meta) fn clear(&mut self) {
        self.cat_par_pext = None;
        self.par_pext = None;
        self.fmt_pext = None;
        self.par_state_addr = 0;
        self.par_allowed.clear();
        self.fmt_state_addr = 0;
        self.fmt_allowed.clear();
    }
}

fn resolve_keyed_pext<C: Core>(rt: &mut Rt<H<C>>, slot_name: &str) -> R<Option<Obj>> {
    let Some(f) = rt.find_str(slot_name) else { return Ok(None) };
    let attr = rt.call_objs(f, Vec::new())?;
    let attr = attr.borrow().downcast::<KeyedDeclsAttribute<Any>>().map_err(Trap)?;
    Ok(Some(attr.ext().ext().erase().to_owned()))
}

fn ensure_attr_pexts<C: Core>(rt: &mut Rt<H<C>>) -> R<bool> {
    if rt.host.parsing.pp_attrs.cat_par_pext.is_none() {
        let Some(p) = resolve_keyed_pext(rt, "Lean.PrettyPrinter.categoryParenthesizerAttribute")? else { return Ok(false) };
        rt.host.parsing.pp_attrs.cat_par_pext = Some(p);
    }
    if rt.host.parsing.pp_attrs.par_pext.is_none() {
        let Some(p) = resolve_keyed_pext(rt, "Lean.PrettyPrinter.parenthesizerAttribute")? else { return Ok(false) };
        rt.host.parsing.pp_attrs.par_pext = Some(p);
    }
    if rt.host.parsing.pp_attrs.fmt_pext.is_none() {
        let Some(p) = resolve_keyed_pext(rt, "Lean.PrettyPrinter.formatterAttribute")? else { return Ok(false) };
        rt.host.parsing.pp_attrs.fmt_pext = Some(p);
    }
    Ok(true)
}

fn keyed_ext_state<C: Core>(rt: &mut Rt<H<C>>, pext: Ref<'_>, checked_env: env::Env<'_>) -> R<Option<Obj>> {
    let stack = env::persistent_state_default_in(rt, pext, checked_env)?;
    let stack = stack.borrow().downcast::<ScopedStateStack<Any, Any, Any>>().map_err(Trap)?;
    Ok(stack.state_stack().uncons().map(|(top, _)| top.state().to_owned()))
}

/// First non-erased `AttributeEntry` in a `KeyedDeclsAttribute.ExtensionState` for `key`.
fn first_active_entry<'a>(
    ext_state: Ref<'a>,
    key: Ref<'_, lean::Name>,
) -> Option<Ref<'a, KeyedAttributeEntry<Any>>> {
    let table = ext_state.field(1).downcast::<lean::SMap<lean::Name, Any>>().ok()?;
    let list_any = keyed_decls::smap_find_name(table, key)?;
    let list = list_any.downcast::<List<KeyedAttributeEntry<Any>>>().ok()?;
    let erased = ext_state.field(3).downcast::<lean::PersistentHashMap<lean::Name, Any>>().ok()?;
    for entry in list.iter() {
        let decl = entry.to_o_lean_entry().decl_name();
        if !keyed_decls::phset_contains_name(erased, decl) {
            return Some(entry);
        }
    }
    None
}

fn name_root_str(mut n: Ref<'_, lean::Name>) -> Option<&[u8]> {
    let mut root = None;
    loop {
        match n.view() {
            lean::NameView::Str(s) => {
                root = Some(s.str().bytes());
                n = s.pre();
            }
            lean::NameView::Num(num) => {
                root = None;
                n = num.pre();
            }
            lean::NameView::Anonymous => return root,
        }
    }
}

fn is_core_decl(n: Ref<'_, lean::Name>) -> bool {
    matches!(name_root_str(n), Some(b"Init" | b"Std" | b"Lean"))
}

/// Whether `entry`'s `declName` is the standard auto-synthesized or builtin literal parenthesizer/formatter for `key`.
fn is_standard_kind_entry(
    key: Ref<'_, lean::Name>,
    entry: Ref<'_, KeyedAttributeEntry<Any>>,
    suffix: &[u8],
) -> bool {
    let decl = entry.to_o_lean_entry().decl_name();
    // Standard builtin literal aliases in `Lean/Parser.lean`.
    if let lean::NameView::Str(ks) = key.view()
        && ks.pre().is_scalar()
    {
        let expected: Option<&[u8]> = match ks.str().bytes() {
            b"ident" => Some(b"ident"),
            b"num" => Some(b"numLit"),
            b"scientific" => Some(b"scientificLit"),
            b"char" => Some(b"charLit"),
            b"str" => Some(b"strLit"),
            _ => None,
        };
        if let Some(base) = expected {
            let ns = if suffix == b"parenthesizer" {
                b"Parenthesizer".as_slice()
            } else {
                b"Formatter".as_slice()
            };
            return super::is_name_path(decl, &[b"Lean", b"PrettyPrinter", ns, base, suffix]);
        }
    }
    // `Lean.Doc.Parser.document` has a hand-written `@[builtin_formatter]`.
    if suffix == b"formatter" && super::is_name_path(key, &[b"Lean", b"Doc", b"Parser", b"document"]) {
        return false;
    }
    // Auto-synthesized `k.parenthesizer` / `k.formatter` in core (`Init`/`Std`/`Lean`).
    let lean::NameView::Str(ds) = decl.view() else { return false };
    ds.str().bytes() == suffix && lean_rt::name::eq(ds.pre(), key) && is_core_decl(key)
}

fn category_parenthesizer_is_standard(cat: Ref<'_, lean::Name>, ext_state: Ref<'_>) -> bool {
    let Some(entry) = first_active_entry(ext_state, cat) else {
        // No category parenthesizer: `parenthesizeCategoryCore cat` (handled natively unless `cat` is unknown builtin).
        return !super::is_name_path(cat, &[b"term"])
            && !super::is_name_path(cat, &[b"tactic"])
            && !super::is_name_path(cat, &[b"level"])
            && !super::is_name_path(cat, &[b"rawStx"]);
    };
    let decl = entry.to_o_lean_entry().decl_name();
    if super::is_name_path(cat, &[b"term"]) {
        return super::is_name_path(decl, &[b"Lean", b"PrettyPrinter", b"Parenthesizer", b"term", b"parenthesizer"]);
    }
    if super::is_name_path(cat, &[b"tactic"]) {
        return super::is_name_path(decl, &[b"Lean", b"PrettyPrinter", b"Parenthesizer", b"tactic", b"parenthesizer"]);
    }
    if super::is_name_path(cat, &[b"level"]) {
        return super::is_name_path(decl, &[b"Lean", b"PrettyPrinter", b"Parenthesizer", b"level", b"parenthesizer"]);
    }
    if super::is_name_path(cat, &[b"rawStx"]) {
        return super::is_name_path(decl, &[b"Lean", b"PrettyPrinter", b"Parenthesizer", b"rawStx", b"parenthesizer"]);
    }
    false
}

/// Parse pretty-printer options from `Core.Context.options`. Returns `None` if tracing or `pp.oneline` is enabled,
/// or `format.indent` overflows `i64`.
fn read_pp_opts(opts: Ref<'_, lean::Options>, need_fmt: bool) -> Option<PrettyOpts> {
    PP_OPT_KEYS.with(|k| {
        if options::bool_in(opts, k.trace_pp.borrow(), false)
            || options::bool_in(opts, k.trace_par.borrow(), false)
            || options::bool_in(opts, k.trace_par_bt.borrow(), false)
            || options::bool_in(opts, k.trace_par_in.borrow(), false)
            || (need_fmt && (
                options::bool_in(opts, k.trace_fmt.borrow(), false)
                || options::bool_in(opts, k.trace_fmt_bt.borrow(), false)
                || options::bool_in(opts, k.trace_fmt_in.borrow(), false)
                || options::bool_in(opts, k.pp_oneline.borrow(), false)
            ))
        {
            return None;
        }
        let sanitize_names = options::bool_in(opts, k.pp_sanitize_names.borrow(), true);
        let force_parens = options::bool_in(opts, k.pp_parens.borrow(), false);
        let unicode = options::bool_in(opts, k.pp_unicode.borrow(), true);
        let indent_u = options::nat_in_small(opts, k.format_indent.borrow(), DEF_INDENT as usize)?;
        let indent = i64::try_from(indent_u).ok()?;
        Some(PrettyOpts { sanitize_names, force_parens, unicode, indent })
    })
}

/// Convert Lean `Syntax` to `crate::parse::stx::Stx` for pretty-printing.
/// Returns `Ok(None)` when `SourceInfo.original` references a string other than `text_addr`.
fn stx_of_lean_for_pp<C: Core>(
    h: &mut MetaHost<C>,
    s: Ref<'_, lean::Syntax>,
    text_addr: usize,
) -> R<Option<Stx>> {
    let info_checked = |i: Ref<'_, lean::SourceInfo>| -> R<Option<Info>> {
        if let SourceInfoView::Original(x) = i.view() {
            if x.leading().str().addr() != text_addr || x.trailing().str().addr() != text_addr {
                return Ok(None);
            }
        }
        Ok(Some(info_of(i)?))
    };
    Ok(Some(match s.view() {
        SyntaxView::Missing => Stx::Missing,
        SyntaxView::Node(x) => {
            let Some(info) = info_checked(x.info())? else { return Ok(None) };
            let k = native_name_ref(h, x.kind());
            let mut args = Vec::with_capacity(x.args().len());
            for a in x.args().iter() {
                let Some(child) = stx_of_lean_for_pp(h, a, text_addr)? else { return Ok(None) };
                args.push(child);
            }
            Stx::Node(info, k, args.into())
        }
        SyntaxView::Atom(x) => {
            let Some(info) = info_checked(x.info())? else { return Ok(None) };
            Stx::Atom(info, x.val().as_str().into())
        }
        SyntaxView::Ident(x) => {
            let Some(info) = info_checked(x.info())? else { return Ok(None) };
            let n = native_name_ref(h, x.val());
            let pre = x.preresolved().iter().map(|p| match p.view() {
                PreresolvedView::Namespace(ns) => Pre::Namespace(native_name_ref(h, ns.ns())),
                PreresolvedView::Decl(d) => Pre::Decl(
                    native_name_ref(h, d.n()),
                    d.fields().iter().map(|f| f.as_str().into()).collect(),
                ),
            }).collect();
            Stx::Ident(info, IdentRaw::EMPTY, n, pre)
        }
    }))
}

fn format_to_lean(f: &Format) -> Obj<lean::Format> {
    match f {
        Format::Nil => Obj::<lean::Format>::nil(),
        Format::Line => Obj::<lean::Format>::line(),
        Format::Align(force) => Obj::<lean::Format>::align(*force),
        Format::Text(s) => Obj::<lean::Format>::text(Obj::string_of(s)),
        Format::Nest(n, inner) => Obj::<lean::Format>::nest(Obj::<Int>::of_i64(*n).erase(), format_to_lean(inner)),
        Format::Append(a, b) => Obj::<lean::Format>::append(format_to_lean(a), format_to_lean(b)),
        Format::Group(inner, beh) => Obj::<lean::Format>::group(
            format_to_lean(inner),
            match beh { Flatten::AllOrNone => 0, Flatten::Fill => 1 },
        ),
        Format::Tag(t, inner) => {
            let tag = synth_pos_to_lean(*t as u32).downcast::<Nat>().expect("Nat tag");
            Obj::<lean::Format>::tag_(tag, format_to_lean(inner))
        }
    }
}

fn run_native_pp<C: Core>(
    rt: &mut Rt<H<C>>,
    cat: Ref<'_, lean::Name>,
    stx: Ref<'_, lean::Syntax>,
    core_ctx: Ref<'_, lean::CoreContext>,
    core_st: Ref<'_, StRef<lean::CoreState>>,
    mode: PrettyMode,
) -> R<Option<PrettyOut>> {
    let need_par = matches!(mode, PrettyMode::All | PrettyMode::Parenthesize);
    let need_fmt = matches!(mode, PrettyMode::All | PrettyMode::Format);
    let Some(pp_opts) = read_pp_opts(core_ctx.to_cold().options(), need_fmt) else {
        return Ok(None);
    };
    if !rt.host.has_elab() || rt.elab().parser_frontend.is_none() {
        return Ok(None);
    }
    let env_obj = core_st.with_value(rt, |s| s.env().to_owned());
    let checked_env = env::Env::resolve(rt, env_obj.borrow())?;
    if !env::parser_state_matches_frontend(rt, checked_env)? {
        return Ok(None);
    }
    if !ensure_attr_pexts(rt)? {
        return Ok(None);
    }
    if need_par {
        let cat_par_pext = rt.host.parsing.pp_attrs.cat_par_pext.as_ref().unwrap().clone();
        let Some(cat_state) = keyed_ext_state(rt, cat_par_pext.borrow(), checked_env)? else { return Ok(None) };
        if !category_parenthesizer_is_standard(cat, cat_state.borrow()) {
            return Ok(None);
        }
    }
    let par_state = if need_par {
        let pext = rt.host.parsing.pp_attrs.par_pext.as_ref().unwrap().clone();
        let Some(st) = keyed_ext_state(rt, pext.borrow(), checked_env)? else { return Ok(None) };
        if rt.host.parsing.pp_attrs.par_state_addr != st.borrow().addr() {
            rt.host.parsing.pp_attrs.par_state_addr = st.borrow().addr();
            rt.host.parsing.pp_attrs.par_allowed.clear();
        }
        Some(st)
    } else {
        None
    };
    let fmt_state = if need_fmt {
        let pext = rt.host.parsing.pp_attrs.fmt_pext.as_ref().unwrap().clone();
        let Some(st) = keyed_ext_state(rt, pext.borrow(), checked_env)? else { return Ok(None) };
        if rt.host.parsing.pp_attrs.fmt_state_addr != st.borrow().addr() {
            rt.host.parsing.pp_attrs.fmt_state_addr = st.borrow().addr();
            rt.host.parsing.pp_attrs.fmt_allowed.clear();
        }
        Some(st)
    } else {
        None
    };

    let file_source = core_ctx.to_cold().file_map().source().to_owned();
    let orig_addr = if matches!(mode, PrettyMode::Parenthesize) {
        rt.host.source.borrow().addr()
    } else {
        file_source.borrow().addr()
    };
    let Some(native_stx) = stx_of_lean_for_pp(&mut rt.host, stx, orig_addr)? else {
        return Ok(None);
    };
    let cat_name = native_name_ref(&mut rt.host, cat);

    // Pre-populate per-kind allow-list decisions for every kind present in `native_stx` (plus literal kinds)
    // before borrowing `Elab` mutably for `ParserFrontend::pretty_print_category`.
    let mut par_cache = std::mem::take(&mut rt.host.parsing.pp_attrs.par_allowed);
    let mut fmt_cache = std::mem::take(&mut rt.host.parsing.pp_attrs.fmt_allowed);

    let mut check_kind = |h: &mut MetaHost<C>, k: Name| {
        if let Some(st) = &par_state
            && !par_cache.contains_key(&k)
        {
            let lk = lean_name_ref(h, k);
            let ok = match first_active_entry(st.borrow(), lk) {
                None => true,
                Some(entry) => is_standard_kind_entry(lk, entry, b"parenthesizer"),
            };
            par_cache.insert(k, ok);
        }
        if let Some(st) = &fmt_state
            && !fmt_cache.contains_key(&k)
        {
            let lk = lean_name_ref(h, k);
            let ok = match first_active_entry(st.borrow(), lk) {
                None => true,
                Some(entry) => is_standard_kind_entry(lk, entry, b"formatter"),
            };
            fmt_cache.insert(k, ok);
        }
    };

    // Walk `native_stx` once to verify every node kind (and `ident`/`atom` leaves) against `par_state`/`fmt_state`.
    let mut stack = vec![&native_stx];
    let ident_k = rt.elab().m.st().names.of("ident");
    while let Some(node) = stack.pop() {
        match node {
            Stx::Node(_, k, args) => {
                check_kind(&mut rt.host, *k);
                for a in args.iter() {
                    stack.push(a);
                }
            }
            Stx::Ident(..) => check_kind(&mut rt.host, ident_k),
            Stx::Atom(..) | Stx::Missing => {}
        }
    }
    // Also pre-check `Lean.Parser.Term.paren` / `Tactic.paren` / `Level.paren` / `hygienicLParen` / `hygieneInfo`
    // which the parenthesizer may synthesize when wrapping terms in parentheses before formatting.
    if need_fmt {
        for synth_k in [
            "Lean.Parser.Term.paren",
            "Lean.Parser.Term.hygienicLParen",
            "hygieneInfo",
            "Lean.Parser.Tactic.paren",
            "Lean.Parser.Tactic.tacticSeq",
            "Lean.Parser.Tactic.tacticSeq1Indented",
            "Lean.Parser.Level.paren",
        ] {
            let k = rt.elab().m.st().names.of(synth_k);
            check_kind(&mut rt.host, k);
        }
    }

    // Any kind not in the cache (e.g. a synthetic kind produced by `parserOfStack`) conservatively returns `false`
    // and falls back to Lean.
    let mut allow_par = |k: Name| par_cache.get(&k).copied().unwrap_or(false);
    let mut allow_fmt = |k: Name| fmt_cache.get(&k).copied().unwrap_or(false);

    let Some(mut frontend) = rt.elab().parser_frontend.take() else {
        rt.host.parsing.pp_attrs.par_allowed = par_cache;
        rt.host.parsing.pp_attrs.fmt_allowed = fmt_cache;
        return Ok(None);
    };
    let out = frontend.pretty_print_category(
        rt.elab(),
        cat_name,
        &native_stx,
        mode,
        pp_opts,
        file_source.borrow().as_str(),
        &mut allow_par,
        &mut allow_fmt,
    );
    rt.elab().parser_frontend = Some(frontend);
    rt.host.parsing.pp_attrs.par_allowed = par_cache;
    rt.host.parsing.pp_attrs.fmt_allowed = fmt_cache;
    match out {
        Some(Ok(res)) => Ok(Some(res)),
        Some(Err(_)) | None => Ok(None),
    }
}

lean_rt::prim! {
    fn pp_category[C: Core](rt: MetaHost<C>) for lean_rt::overrides::PrettyPrinterPpCategory => (cat, stx, core_ctx, core_st, w) -> Obj<lean::EstOut<Any, Any, lean::Format>> {
        if let Some(PrettyOut::Format(fmt)) = run_native_pp(rt, cat.borrow(), stx.borrow(), core_ctx, core_st, PrettyMode::All)? {
            return Ok(Obj::<lean::EstOut<Any, Any, lean::Format>>::ok(format_to_lean(&fmt)));
        }
        rt.fallback_fn((cat, stx, core_ctx, core_st, w))
    }
}

lean_rt::prim! {
    fn parenthesize_category[C: Core](rt: MetaHost<C>) for lean_rt::overrides::PrettyPrinterParenthesizeCategory => (cat, stx, core_ctx, core_st, w) -> Obj<lean::EstOut<Any, Any, lean::Syntax>> {
        if let Some(PrettyOut::Stx(out_stx)) = run_native_pp(rt, cat.borrow(), stx.borrow(), core_ctx, core_st, PrettyMode::Parenthesize)? {
            let s = out_stx.to_syntax();
            let lean_stx = to_lean_owned(&mut rt.host, &s);
            return Ok(Obj::<lean::EstOut<Any, Any, lean::Syntax>>::ok(lean_stx));
        }
        rt.fallback_fn((cat, stx, core_ctx, core_st, w))
    }
}

lean_rt::prim! {
    fn format_category[C: Core](rt: MetaHost<C>) for lean_rt::overrides::PrettyPrinterFormatCategory => (cat, stx, core_ctx, core_st, w) -> Obj<lean::EstOut<Any, Any, lean::Format>> {
        if let Some(PrettyOut::Format(fmt)) = run_native_pp(rt, cat.borrow(), stx.borrow(), core_ctx, core_st, PrettyMode::Format)? {
            return Ok(Obj::<lean::EstOut<Any, Any, lean::Format>>::ok(format_to_lean(&fmt)));
        }
        rt.fallback_fn((cat, stx, core_ctx, core_st, w))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.over_sig(pp_category::<C>());
    rt.over_sig(parenthesize_category::<C>());
    rt.over_sig(format_category::<C>());
}
