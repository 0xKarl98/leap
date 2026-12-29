import Lean
open Lean Elab Command
set_option linter.all false

/-! Syntax definitions that use a section variable, directly and inside a `let rec` (#1210): each is refused, and the next
command runs. -/

section
variable (n : Nat)
elab "byCapture" : term => return mkNatLit n
#check Nat.succ
elab "byAux" : term => do
  let rec f : Nat → Nat
    | 0 => n
    | Nat.succ k => f k + 1
  return mkNatLit (f 3)
#check Nat.succ
end
