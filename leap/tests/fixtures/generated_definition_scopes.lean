import Lean
/-! The definitions that `macro_rules`, `macro`, `elab_rules`, `elab` and `notation` make have the macro scopes that
elaborating Lean's syntax of them gives (#969). -/
open Lean Elab Command

syntax "my_rules " term : term
macro_rules | `(my_rules $x) => `($x + 1)
macro_rules
  | `(my_rules 0) => `(1)
  | `(my_rules ($x)) => do
    let y ← `(fun z => z + $x)
    `($y 1)
macro_rules (kind := termMy_rules_) | stx => Macro.throwUnsupported
macro "my_macro " x:term : term => `($x + 2)
macro "my_many " xs:ident* : command => `(variable {$xs* : Nat})
macro "my_do " x:term : tactic => do
  let t ← `(tactic| exact $x)
  return t
syntax "my_elab " term : term
elab_rules : term | `(my_elab $x) => Term.elabTerm x none
elab_rules : term <= ty | `(my_elab $x) => Term.elabTerm x ty
elab "my_term " x:term : term => Term.elabTerm x none
elab "my_typed " x:term : term <= ty => Term.elabTerm x ty
elab "my_tactic " x:term : tactic => do Tactic.evalTactic (← `(tactic| exact $x))
elab "my_command " x:ident : command => do logInfo x
notation "my_notation " x => Nat.succ x
infixl:65 " my_plus " => Nat.add
local notation "my_local" => Nat.zero

/-- The binders of `e` with macro scopes, in order. -/
partial def scopes (e : Expr) : Array (Name × List MacroScope) := (go e |>.run #[]).2 where
  go (e : Expr) : StateM (Array (Name × List MacroScope)) Unit := do
    let bound (n : Name) := if n.hasMacroScopes then modify (·.push (n.eraseMacroScopes, (extractMacroScopes n).scopes)) else pure ()
    match e with
    | .lam n t b _ | .forallE n t b _ => bound n; go t; go b
    | .letE n t v b _ => bound n; go t; go v; go b
    | .app f a => go f; go a
    | .mdata _ e | .proj _ _ e => go e
    | _ => pure ()

run_cmd do
  let env ← getEnv
  let made := env.constants.map₂.toList.filter fun (n, _) => (n.toString.splitOn "_aux_").length > 1 && !n.isInternalDetail
  for (n, c) in made.toArray.qsort (·.1.toString < ·.1.toString) do
    let some v := c.value? | continue
    logInfo m!"{(privateToUserName n).eraseMacroScopes}: {scopes v}"

example : (my_rules (3)) = 4 := rfl
example : (my_macro 1) = 3 := rfl
example : (my_term 1) = 1 := rfl
example : (my_typed 1 : Nat) = 1 := rfl
example : (my_notation 1) = 2 := rfl
example : 1 = 1 := by my_do rfl
example : 1 = 1 := by my_tactic rfl
#check 1 my_plus 2
#check my_notation 1
#check my_local
my_command hello
my_many a b
#check a + b
