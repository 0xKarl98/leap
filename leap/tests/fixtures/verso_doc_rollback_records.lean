module
import Lean

set_option doc.verso true

/-!
```lean +warning
theorem who : True := trivial
@[simp] theorem fakeSimp : False := sorry
attribute [simp] fakeSimp in
#guard true
theorem what : False := sorry
```
-/

/--
```lean +warning
theorem docWhat : False := sorry
```
-/
@[expose] public def documented : Nat := 1

/--
```lean +warning -show
theorem hiddenWho : True := trivial
theorem hiddenWhat : False := sorry
```
-/
@[expose] public def documentedHidden : Nat := 2

public theorem afterDoc : documented + documentedHidden = 3 := rfl

public theorem noLeakedSimp : True := by
  fail_if_success (have : False := by simp)
  trivial

open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  for n in [`who, `fakeSimp, `what, `docWhat, `hiddenWho, `hiddenWhat] do
    if env.contains n then
      throwError "rolled-back constant leaked: {n}"
    if (← findDeclarationRanges? n).isSome then
      throwError "rolled-back declRanges leaked: {n}"
  if (← findDeclarationRanges? ``documented).isNone then
    throwError "missing declRanges for documented"
  let thms ← getSimpTheorems
  if thms.isLemma (.decl `fakeSimp) then
    throwError "rolled-back simp theorem leaked"
