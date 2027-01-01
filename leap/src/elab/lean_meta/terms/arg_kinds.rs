//! `NormalizePattern.getPatternArgKinds` (EMatchTheorem.lean), which `grind` asks of the head of each application in a
//! pattern: read off the binders of a constant's type where their form decides the kind, which needs no context of free
//! variables, no inference and no reduction. Lean's function answers for everything else.
#![forbid(unsafe_code)]
use super::*;
use super::classify::{ZeroCheck, always_zero_native_subst, native_const_type};
use crate::expr::{BI, E, Expr};
use crate::level::{LNode, Level};
use crate::name::Name;
use lean_rt::typed::Erased;
use lean_rt::view::{Array, IoResult};
use lean_rt::views::ConstantInfoView;
use smallvec::SmallVec;

/// `PatternArgKind`, by its constructors' indices.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Kind { Relevant, InstImplicit, Proof, TypeFormer, OutParam }

/// The constant asked about: its universe parameters and the levels given for them.
struct Head<'a> {
    params: SmallVec<[Name; 4]>,
    levels: SmallVec<[Ref<'a, lean::Level>; 4]>,
}

/// What the type of an argument says of it.
enum Of {
    /// `Sort u` or `As → Sort u`: with no `As`, the level.
    Sort(Option<Level>),
    /// A type or `As → B` for a type `B`: whether it is a proposition, and whether it is a class.
    Value { proof: bool, class: bool },
}

/// A node of the type read, each time it is.
fn node<C: Core>(rt: &mut Rt<H<C>>, e: Expr) -> E {
    crate::units::unit(crate::units::Path::Traverse);
    rt.elab().m.st_ref().get(e)
}

/// The type `e` without an `outParam` around it, and whether there was one. None when `outParam` isn't reducible in
/// `env`, where Lean's reductions stop at it.
fn without_out_param<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, e: Expr) -> R<Option<(Expr, bool)>> {
    let E::App(f, a) = node(rt, e) else { return Ok(Some((e, false))) };
    let E::Const(c, _) = node(rt, f) else { return Ok(Some((e, false))) };
    let st = rt.elab().m.st_ref();
    if !st.names.prefix(c).is_anon() || st.names.find_sym("outParam").is_none_or(|s| st.names.part(c) != crate::name::Part::Str(s)) {
        return Ok(Some((e, false)));
    }
    let name = super::super::syntax::lean_name_owned(&mut rt.host, c);
    Ok((super::super::boundary::reducibility_status_cached(rt, env, name.borrow())? == 0).then_some((a, true)))
}

/// The level `u` of the `Sort u` that `n` arguments lead to in the type `ty`, when its binders are all there.
fn sort_after<C: Core>(rt: &mut Rt<H<C>>, mut ty: Expr, n: usize) -> Option<Level> {
    for _ in 0..n {
        let E::Pi(_, _, _, b) = node(rt, ty) else { return None };
        ty = b;
    }
    match node(rt, ty) { E::Sort(u) => Some(u), _ => None }
}

/// `Level.isAlwaysZero` of `u`, a level in the constant's parameters, none when a level given for one has metavariables.
fn zero<C: Core>(rt: &mut Rt<H<C>>, u: Level, head: &Head<'_>) -> R<Option<bool>> {
    Ok(match always_zero_native_subst(rt, u, &head.params, &head.levels)? {
        ZeroCheck::True => Some(true),
        ZeroCheck::False => Some(false),
        ZeroCheck::HasMVar => None,
    })
}

/// [`zero`] of `u`, a level in the parameters `params` of a constant in the type, which has the levels `levels` there.
fn zero_in<C: Core>(rt: &mut Rt<H<C>>, u: Level, params: &[Name], levels: &[Level], head: &Head<'_>) -> R<Option<bool>> {
    match rt.elab().m.st_ref().lv.get(u) {
        LNode::Zero => Ok(Some(true)),
        LNode::Succ(_) => Ok(Some(false)),
        LNode::MVar(_) => Ok(None),
        LNode::Param(p) => match params.iter().position(|&q| q == p) {
            Some(i) => zero(rt, levels[i], head),
            None => Ok(Some(false)),
        },
        LNode::IMax(_, b) => zero_in(rt, b, params, levels, head),
        LNode::Max(a, b) => Ok(match zero_in(rt, a, params, levels, head)? {
            Some(true) => zero_in(rt, b, params, levels, head)?,
            other => other,
        }),
    }
}

/// What the type `ty` says of an argument, under the binders whose types are `types`. None when that takes unfolding,
/// or a look at the value of an argument.
fn of_type<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, types: &mut SmallVec<[Expr; 16]>, mut ty: Expr, head: &Head<'_>) -> R<Option<Of>> {
    let outer = types.len();
    while let E::Pi(_, _, d, b) = node(rt, ty) {
        types.push(d);
        ty = b;
    }
    let mut args: SmallVec<[Expr; 8]> = SmallVec::new();
    let mut f = ty;
    while let E::App(g, a) = node(rt, f) {
        args.push(a);
        f = g;
    }
    args.reverse();
    match node(rt, f) {
        E::Sort(u) if args.is_empty() => Ok(Some(Of::Sort((types.len() == outer).then_some(u)))),
        // A free variable: its application is stuck, and no class.
        E::BVar(i) => {
            let Some(at) = types.len().checked_sub(i as usize + 1) else { return Ok(None) };
            let Some((ty, _)) = without_out_param(rt, env, types[at])? else { return Ok(None) };
            let Some(u) = sort_after(rt, ty, args.len()) else { return Ok(None) };
            Ok(zero(rt, u, head)?.map(|proof| Of::Value { proof, class: false }))
        }
        E::Const(c, us) => {
            let name = super::super::syntax::lean_name_owned(&mut rt.host, c);
            let Some(class) = super::super::env::is_class_in_env(rt, env, name.borrow())? else { return Ok(None) };
            let Some(info) = super::super::env::lookup_constant_info(rt, env, name.borrow())? else { return Ok(None) };
            match info.borrow().view() {
                ConstantInfoView::InductInfo(_) => {}
                // A projection of a free variable is stuck too.
                ConstantInfoView::DefnInfo(_) => {
                    let projection = lean_rt::calls::get_projection_fn_info(rt, env.to_owned(), name.clone())?;
                    let Some(projection) = projection.borrow().get() else { return Ok(None) };
                    let params = projection.field(1);
                    if !params.is_scalar() { return Ok(None); }
                    let Some(&value) = args.get(params.unbox()) else { return Ok(None) };
                    if !matches!(node(rt, value), E::BVar(_)) { return Ok(None); }
                }
                _ => return Ok(None),
            }
            let val = super::levels::constant_val(info.borrow());
            let Some(ty) = native_const_type(rt, val.type_()) else { return Ok(None) };
            let Some(u) = sort_after(rt, ty, args.len()) else { return Ok(None) };
            let params: SmallVec<[Name; 4]> = val.level_params().iter().map(|n| super::super::syntax::native_name_ref(&mut rt.host, n)).collect();
            let levels: SmallVec<[Level; 4]> = SmallVec::from_slice(rt.elab().m.st_ref().lv.list_get(us));
            if params.len() != levels.len() { return Ok(None); }
            Ok(zero_in(rt, u, &params, &levels, head)?.map(|proof| Of::Value { proof, class }))
        }
        _ => Ok(None),
    }
}

/// Set `used` at each of its binders that `e` mentions, under all of them or the first `outer`.
fn mark_used<C: Core>(rt: &mut Rt<H<C>>, e: Expr, outer: usize, used: &mut [bool]) {
    let mut todo: SmallVec<[(Expr, usize); 32]> = smallvec::smallvec![(e, 0)];
    let mut seen: rustc_hash::FxHashSet<(Expr, usize)> = Default::default();
    while let Some((e, under)) = todo.pop() {
        // None of them in it.
        let range = rt.elab().m.st_ref().ex.lbr(e);
        if range < crate::expr::LBR_SATURATED && range as usize <= under { continue; }
        let n = node(rt, e);
        if !matches!(n, E::BVar(_)) && !seen.insert((e, under)) { continue; }
        match n {
            E::BVar(i) => if let Some(at) = (i as usize).checked_sub(under).and_then(|i| outer.checked_sub(i + 1)) { used[at] = true },
            E::App(f, a) => todo.extend([(f, under), (a, under)]),
            E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => todo.extend([(d, under), (b, under + 1)]),
            E::Let(_, t, v, b, _) => todo.extend([(t, under), (v, under), (b, under + 1)]),
            E::Proj(_, _, x) | E::MData(_, x) => todo.push((x, under)),
            _ => {}
        }
    }
}

/// The kinds of the first `n` arguments of a constant of the type `ty`.
fn kinds<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, mut ty: Expr, n: usize, head: &Head<'_>) -> R<Option<SmallVec<[Kind; 16]>>> {
    let mut binders: SmallVec<[(Expr, BI); 16]> = SmallVec::new();
    for _ in 0..n {
        let E::Pi(_, bi, d, b) = node(rt, ty) else { return Ok(None) };
        binders.push((d, bi));
        ty = b;
    }
    let mut types: SmallVec<[Expr; 16]> = SmallVec::new();
    let mut out: SmallVec<[Kind; 16]> = SmallVec::new();
    for (i, &(d, bi)) in binders.iter().enumerate() {
        let Some((inner, is_out)) = without_out_param(rt, env, d)? else { return Ok(None) };
        let of = of_type(rt, env, &mut types, inner, head)?;
        types.truncate(i);
        types.push(d);
        out.push(match of {
            None => return Ok(None),
            Some(Of::Sort(u)) => {
                let prop = match u { Some(u) => zero(rt, u, head)?, None => Some(false) };
                let Some(prop) = prop else { return Ok(None) };
                if prop { Kind::Relevant } else { Kind::TypeFormer }
            }
            Some(Of::Value { proof: true, .. }) => Kind::Proof,
            Some(Of::Value { class, .. }) if class || bi == BI::Inst => Kind::InstImplicit,
            Some(Of::Value { .. }) => if is_out { Kind::OutParam } else { Kind::Relevant },
        });
    }
    // A type former is one when Lean's `hasFwdDeps` holds: a later argument's type mentions it, or the result's.
    if let Some(first) = out.iter().position(|&k| k == Kind::TypeFormer) {
        let mut used: SmallVec<[bool; 16]> = smallvec::smallvec![false; n];
        for (i, &(d, _)) in binders.iter().enumerate().skip(first + 1) { mark_used(rt, d, i, &mut used); }
        mark_used(rt, ty, n, &mut used);
        for (kind, used) in out.iter_mut().zip(used) {
            if *kind == Kind::TypeFormer && !used { *kind = Kind::Relevant; }
        }
    }
    Ok(Some(out))
}

lean_rt::prim! {
    /// `getPatternArgKinds (f) (numArgs)`. Diagnostics and a dependency record have what Lean's function looks up, and a
    /// custom unfolding predicate can stop at `outParam`.
    fn pattern_arg_kinds[C: Core](rt: H<C>) for lean_rt::overrides::GrindGetPatternArgKinds => (f, n, mctx, ms, cctx, cs, w) -> Obj<IoResult<Array<Any>>> {
        if !super::super::options::core_diag(cctx) && !cctx.is_recording_deps()
            && mctx.custom_can_unfold_predicate().get().is_none() && mctx.keyed_config().config().can_unfold_predicate_config() == 0
            && let Some(n) = n.borrow().small()
            && let ExprView::Const(c) = f.borrow().view(rt)?
        {
            let (name, levels) = (c.decl_name(rt)?, c.us(rt)?);
            let env = cs.get_owned().borrow().env().to_owned();
            if let Some(info) = super::super::env::lookup_constant_info(rt, env.borrow(), name)? {
                let val = super::levels::constant_val(info.borrow());
                let head = Head {
                    params: val.level_params().iter().map(|n| super::super::syntax::native_name_ref(&mut rt.host, n)).collect(),
                    levels: levels.iter().collect(),
                };
                if head.params.len() == head.levels.len()
                    && let Some(ty) = native_const_type(rt, val.type_())
                    && let Some(kinds) = kinds(rt, env.borrow(), ty, n, &head)?
                {
                    return Ok(Obj::<IoResult<_>>::ok(Obj::array_of(kinds.iter().map(|&k| Obj::scalar(k as usize)))));
                }
            }
        }
        rt.fallback_fn((f, n, mctx, ms, cctx, cs, w))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(pattern_arg_kinds::<C>());
}
