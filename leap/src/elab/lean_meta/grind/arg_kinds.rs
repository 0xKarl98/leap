//! `NormalizePattern.getPatternArgKinds` (EMatchTheorem.lean), which the patterns of every `grind` theorem and every
//! local hypothesis ask for each function in them: Lean's answer for a constant is kept.
#![forbid(unsafe_code)]
use super::*;
use lean_rt::view::Array;

/// What the kinds of a constant's arguments depend on besides the constant and the environment.
#[derive(PartialEq, Eq, Hash)]
struct Key {
    hash: u32,
    args: usize,
    config: u64,
    options: u16,
}

/// The kinds of constants' arguments in `Reducibility`'s environment, as the engine's constant lookups of `generation`
/// answer them.
#[derive(Default)]
pub(in crate::elab::lean_meta) struct PatternArgKinds {
    generation: u64,
    kinds: rustc_hash::FxHashMap<Key, (Obj<lean::Expr>, Obj<Array<Any>>)>,
}

impl PatternArgKinds {
    pub fn clear(&mut self) {
        self.kinds.clear();
    }

    /// The kinds kept for lookups of `generation`, those of another dropped.
    fn at(&mut self, generation: u64) -> &mut Self {
        if self.generation != generation {
            self.kinds.clear();
            self.generation = generation;
        }
        self
    }
}

/// The key of `f`'s first `n` arguments, for a constant without metavariables. Under a custom unfolding predicate the
/// answer can differ each time, and diagnostics and a dependency record count what the computation looks up.
fn key<C: Core>(
    rt: &mut Rt<H<C>>, f: Ref<lean::Expr>, n: Ref<lean_rt::view::Nat>, ctx: Ref<lean::MetaContext>, core: Ref<lean::CoreContext>,
) -> R<Option<Key>> {
    if !matches!(f.view(rt)?, ExprView::Const(_))
        || ctx.custom_can_unfold_predicate().get().is_some()
        || core.is_recording_deps()
        || super::super::options::core_diag(core)
    {
        return Ok(None);
    }
    let Some(args) = n.small() else { return Ok(None) };
    let data = super::super::handles::expr_flags(rt, f.erase())?;
    let config = ctx.keyed_config().key();
    Ok((data & (3 << 41) == 0).then(|| Key { hash: data as u32, args, config, options: core.option_flags() }))
}

lean_rt::prim! {
    /// `getPatternArgKinds (f) (numArgs)`.
    fn pattern_arg_kinds[C: Core](rt: H<C>) for lean_rt::overrides::GrindGetPatternArgKinds => (f, n, mctx, ms, cctx, cs, w) -> Obj<IoResult<Array<Any>>> {
        let Some(key) = key(rt, f.borrow(), n.borrow(), mctx, cctx)? else {
            return rt.fallback_fn((f, n, mctx, ms, cctx, cs, w));
        };
        let env = cs.get_owned().borrow().env().to_owned();
        super::super::boundary::reducibility_at(rt, env.borrow());
        let generation = super::super::env::memo_generation(&mut rt.host);
        if let Some((constant, kinds)) = rt.host.reducibility.pattern_arg_kinds.at(generation).kinds.get(&key).cloned()
            && terms::eq(rt, constant.borrow(), f.borrow(), false)?
        {
            return Ok(Obj::<IoResult<_>>::ok(kinds));
        }
        let constant = f.clone();
        let out: Obj<IoResult<Array<Any>>> = rt.fallback_fn((f, n, mctx, ms, cctx, cs, w))?;
        if let Some(kinds) = out.borrow().ok() {
            super::super::boundary::reducibility_at(rt, env.borrow());
            if super::super::env::memo_generation(&mut rt.host) == generation {
                rt.host.reducibility.pattern_arg_kinds.at(generation).kinds.insert(key, (constant, kinds.to_owned()));
            }
        }
        Ok(out)
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(pattern_arg_kinds::<C>());
}
