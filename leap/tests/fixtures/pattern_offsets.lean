import Lean

/-! The terms of definitions with functions in inaccessible patterns, such as `succ _`: their equations, values and names are stock's. -/

open Nat
inductive Fin2 : Nat → Type
  | fz {n} : Fin2 (succ n)
  | fs {n} : Fin2 n → Fin2 (succ n)

namespace Fin2
def insertPerm : ∀ {n}, Fin2 n → Fin2 n → Fin2 n
  | _, @fz _, @fz _ => fz
  | _, @fz _, @fs _ j => fs j
  | _, @fs (succ _) _, @fz _ => fs fz
  | _, @fs (succ _) i, @fs _ j =>
    match insertPerm i j with
    | fz => fz
    | fs k => fs (fs k)
end Fin2

inductive CofixA (F : Type) (B : F → Type) : Nat → Type
  | continue : CofixA F B 0
  | intro {n} : ∀ a, (B a → CofixA F B n) → CofixA F B (succ n)
def truncate {F B} : ∀ {n : Nat}, CofixA F B (n + 1) → CofixA F B n
  | 0, CofixA.intro _ _ => CofixA.continue
  | succ _, CofixA.intro i f => CofixA.intro i <| truncate ∘ f
def smaller : ∀ {n}, Fin2 (succ (n + 1)) → Nat → Fin2 (n + 1)
  | succ _, @Fin2.fz (succ _), Nat.succ _ => Fin2.fz
  | _, Fin2.fs i, Nat.add _ 1 => i
  | _, _, _ => Fin2.fz

open Lean Meta

/-- `e` with its binder names and annotations. -/
partial def dump : Expr → String
  | .app f a => s!"({dump f} {dump a})"
  | .lam n t b i => s!"(fun {n}{repr i}:{dump t}. {dump b})"
  | .forallE n t b i => s!"(pi {n}{repr i}:{dump t}. {dump b})"
  | .letE n t v b _ => s!"(let {n}:{dump t}:={dump v}. {dump b})"
  | .mdata m e => s!"[MD {m} {dump e}]"
  | .proj s i e => s!"{dump e}.{s}.{i}"
  | .const n _ => s!"{n}"
  | .bvar i => s!"#{i}"
  | .lit (.natVal n) => s!"{n}"
  | e => toString e

run_meta
  for n in [``Fin2.insertPerm, `Fin2.insertPerm._f, ``truncate, `truncate._f, ``smaller, `smaller.match_1] do
    if let some c := (← getEnv).find? n then IO.println s!"{n}: {dump c.type}\n   := {dump (c.value? true).get!}"
  for n in [``Fin2.insertPerm, ``truncate, ``smaller] do
    for e in (← getEqnsFor? n).get! ++ (← getUnfoldEqnFor? n true).toArray do
      IO.println s!"{e}: {dump (← getConstInfo e).type}"
