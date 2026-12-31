//! A module's own macros whose every alternative's right side is a syntax quotation (`notation`, the mixfix
//! commands, `macro`, `macro_rules`). Lean runs the macro the command declares; the module's code is not compiled,
//! so the expansion is the one that macro computes, done natively: the alternatives' patterns tested as Lean's
//! `match_syntax` tests them (`getHeadInfo`), and the quotation built with its antiquotations substituted, each
//! identifier with the expansion's macro scope in the quotation context (`addMacroScope`) and the names the
//! quotation preresolved it to where the macro was declared. A macro whose definition changes the syntax it binds is
//! left to its code.
use crate::env::Store;
use crate::expr::{E, Expr};
use crate::name::{Name, Names};
use crate::syntax::{Info, Node, Pre, Syntax};
use std::sync::Arc;

/// A pattern of a macro alternative, as Lean's compiled match tests it.
#[derive(Clone, Debug)]
pub enum Pat {
    /// An atom, `_`, or an antiquotation of a syntax category: no test; binds the variable if any.
    Any(Option<Name>),
    /// An antiquotation of node kinds: one of them; binds the variable if any.
    Kinds(Vec<Name>, Option<Name>),
    /// A node of a kind (`isOfKind`), its arguments' patterns tested on `getArg`.
    Node(Name, Vec<Pat>),
    /// A `null` node of exactly as many arguments (`matchesNull`).
    Null(Vec<Pat>),
    /// An identifier, up to macro scopes (`matchesIdent`).
    Ident(Name),
    /// A literal of a kind with its text (`matchesLit`).
    Lit(Name, Arc<str>),
}

/// A quotation's syntax, its antiquotations variables.
#[derive(Clone, Debug)]
pub enum Tmpl {
    Atom(Arc<str>),
    /// An identifier, the names the quotation preresolved it to, and whether the quotation was hygienic (the
    /// `hygiene` option): its identifiers take the expansion's macro scope.
    Ident(Name, Vec<Pre>, bool),
    Node(Name, Vec<Tmpl>),
    /// An antiquotation of a variable, whose syntax takes its place as it is ([`substitutes_unchanged`]).
    Var(Name),
}

/// A macro the module declared, of syntax kind `kind`: its alternatives, tried in order.
#[derive(Clone, Debug)]
pub struct NativeMacro {
    pub decl: Name,
    pub kind: Name,
    pub alts: Vec<(Pat, Tmpl)>,
}

/// Whether `s` matches `p`, the variables it binds pushed to `binds`.
pub fn matches(names: &mut Names, p: &Pat, s: &Syntax, binds: &mut Vec<(Name, Syntax)>) -> bool {
    match p {
        Pat::Any(x) => {
            if let Some(x) = x {
                binds.push((*x, s.clone()));
            }
            true
        }
        Pat::Kinds(ks, x) => {
            let k = s.kind_in(names);
            if !ks.contains(&k) {
                return false;
            }
            if let Some(x) = x {
                binds.push((*x, s.clone()));
            }
            true
        }
        Pat::Node(k, ps) => *k == s.kind() && ps.iter().enumerate().all(|(i, p)| matches(names, p, &s.arg(i), binds)),
        Pat::Null(ps) => {
            let null = names.of("null");
            s.kind() == null && s.nargs() == ps.len() && ps.iter().zip(s.args()).all(|(p, a)| matches(names, p, a, binds))
        }
        Pat::Ident(id) => s.ident_name().is_some_and(|n| names.erase_macro_scopes(n) == names.erase_macro_scopes(*id)),
        Pat::Lit(k, v) => {
            *k == s.kind() && s.nargs() == 1 && matches!(&*s.arg(0).0, Node::Atom(a) if a == v)
        }
    }
}

/// Quoted syntax uses the macro invocation's source information and scope. Antiquoted syntax keeps its own info.
pub fn instantiate(t: &Tmpl, binds: &[(Name, Syntax)], info: Info, scoped: &mut dyn FnMut(Name) -> Name) -> Syntax {
    let node = match t {
        Tmpl::Atom(v) => Node::Atom(v.clone()),
        Tmpl::Ident(n, pre, hygienic) => Node::Ident(if *hygienic { scoped(*n) } else { *n }, crate::syntax::IdentMeta::from_pre(pre.clone())),
        Tmpl::Node(k, args) => Node::Node(*k, args.iter().map(|a| instantiate(a, binds, info, scoped)).collect()),
        Tmpl::Var(x) => return binds.iter().rev().find(|(y, _)| y == x).map(|(_, s)| s.clone()).expect("a pattern variable"),
    };
    Syntax::with_info(node, info)
}

/// Whether the macro that Lean elaborated to `value` puts the syntax its variables are bound to into its quotations as
/// it is. An antiquotation is `TSyntax.raw x`; where its kind is not that of `x`, the elaborator puts the coercion found
/// between the two around `x`, which can build other syntax (`Coe Ident (TSyntax `rcasesPat)`). A coercion that only
/// changes the kind is `TSyntax.mk` of the syntax.
pub fn substitutes_unchanged(st: &mut Store, value: Expr) -> bool {
    let (raw, mk) = (st.names.of("Lean.TSyntax.raw"), st.names.of("Lean.TSyntax.mk"));
    let mut seen = rustc_hash::FxHashSet::default();
    let mut todo = vec![value];
    while let Some(e) = todo.pop() {
        if !seen.insert(e) {
            continue;
        }
        match st.get(e) {
            E::App(f, a) => {
                if matches!(st.get(f), E::App(g, _) if matches!(st.get(g), E::Const(c, _) if c == raw)) {
                    let mut x = a;
                    while let E::MData(_, inner) = st.get(x) {
                        x = inner;
                    }
                    if !matches!(st.get(x), E::BVar(_)) && !matches!(st.get(st.app_fn(x)), E::Const(c, _) if c == mk) {
                        return false;
                    }
                }
                todo.extend([f, a]);
            }
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([t, b]),
            E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
            E::MData(_, x) | E::Proj(_, _, x) => todo.push(x),
            E::BVar(_) | E::FVar(_) | E::MVar(_) | E::Sort(_) | E::Const(..) | E::Nat(_) | E::BigNat(_) | E::Str(_) => {}
        }
    }
    true
}

/// Whether every variable of `t` is one `p` binds.
pub fn closed(p: &Pat, t: &Tmpl) -> bool {
    fn bound(p: &Pat, out: &mut Vec<Name>) {
        match p {
            Pat::Any(x) | Pat::Kinds(_, x) => out.extend(x.iter().copied()),
            Pat::Node(_, ps) | Pat::Null(ps) => ps.iter().for_each(|p| bound(p, out)),
            Pat::Ident(_) | Pat::Lit(..) => {}
        }
    }
    fn uses(t: &Tmpl, vs: &[Name]) -> bool {
        match t {
            Tmpl::Var(x) => vs.contains(x),
            Tmpl::Node(_, ts) => ts.iter().all(|t| uses(t, vs)),
            Tmpl::Atom(_) | Tmpl::Ident(..) => true,
        }
    }
    let mut vs = Vec::new();
    bound(p, &mut vs);
    uses(t, &vs)
}
