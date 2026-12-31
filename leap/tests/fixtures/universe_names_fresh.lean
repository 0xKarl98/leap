import Lean
/-! The proofs of `decreasing_by` and `where … finally` are elaborations of their own: they know neither the header's universe names
nor the scope's, and the names they make start anew. -/
open Lean Elab Term Meta
universe u v
set_option linter.unusedVariables false
set_option linter.checkUnivs false
/-- A sort of a new universe parameter, as Mathlib's `Type*`. -/
elab "TypeS" : term => do levelMVarToParam (.sort (.succ (← mkFreshLevelMVar)))
def dec₁ (α : TypeS) (n : Nat) : Nat := if h : n = 0 then 0 else dec₁ α (n - 1)
termination_by n
decreasing_by
  have : ∀ γ : TypeS, Nonempty (γ → γ) := fun _ => ⟨id⟩
  omega
/-- info: @[irreducible] def dec₁.{u_1} : Type u_1 → Nat → Nat -/
#guard_msgs in
#print sig dec₁
/-- info: theorem dec₁._proof_1.{u_1} : ∀ (n : Nat), ¬n = 0 → n - 1 < n -/
#guard_msgs in
#print sig dec₁._proof_1
def dec₂ (α : TypeS) (β : Type (max u v)) (n : Nat) : Nat := if h : n = 0 then 0 else dec₂ α β (n - 1)
termination_by (fun _ : TypeS => n) PUnit
decreasing_by
  have : ∀ γ : TypeS, Nonempty (γ → γ) := fun _ => ⟨id⟩
  simp_wf; omega
/-- info: @[irreducible] def dec₂.{u, v, u_1} : Type u_1 → Type (max u v) → Nat → Nat -/
#guard_msgs in
#print sig dec₂
/-- error: unknown universe level `u`
---
error: (kernel) declaration has metavariables 'dec₃'
---
error: (kernel) declaration has metavariables 'dec₃.eq_def' -/
#guard_msgs in
def dec₃ (n : Nat) : Nat := if h : n = 0 then 0 else dec₃ (n - 1)
termination_by n
decreasing_by
  have : ∀ γ : Type u, Nonempty (γ → γ) := fun _ => ⟨id⟩
  omega
/-- error: (kernel) invalid reference to undefined universe level parameter 'u_1'
---
error: (kernel) invalid reference to undefined universe level parameter 'u_1' -/
#guard_msgs in
def dec₄ (n m : Nat) : Nat := if h : n = 0 then m else dec₄ (n - 1) (m + 1)
decreasing_by
  have : ∀ γ : TypeS, Nonempty (γ → γ) := fun _ => ⟨id⟩
  simp_wf; omega
theorem fin₁ (α : TypeS) : ∃ n : Nat, n = 0 := ⟨0, ?_⟩
where finally
  have : ∀ γ : TypeS, Nonempty (γ → γ) := fun _ => ⟨id⟩
  rfl
/-- info: theorem fin₁.{u_1} : ∀ (α : Type u_1), ∃ n, n = 0 -/
#guard_msgs in
#print sig fin₁
/-- error: unknown universe level `u` -/
#guard_msgs in
theorem fin₂ : ∃ n : Nat, n = 0 := ⟨0, ?_⟩
where finally
  have : ∀ γ : Type u, Nonempty (γ → γ) := fun _ => ⟨id⟩
  rfl
