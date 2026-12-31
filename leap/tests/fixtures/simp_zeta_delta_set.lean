import Lean
open Lean Meta Elab Tactic
/-! `simp` has two lists of local definitions: those it unfolds (`addLetDeclToUnfold`), and those that its comparisons may see through
(`zetaDeltaSet`). `simp [x]` puts `x` in both; code that calls `simp`, such as aesop, can fill one of them. -/
/-- `simp` with the rule `h`, the local definitions `ls` to unfold, and `zs` as the `zetaDeltaSet`. -/
elab "simp_with " h:ident " unfolding " ls:ident* " seeing " zs:ident* : tactic => do
  let g ← getMainGoal
  g.withContext do
    let mut thms : SimpTheorems := {}
    thms ← thms.add (.fvar (← getFVarId h)) #[] (mkFVar (← getFVarId h))
    for l in ls do thms := thms.addLetDeclToUnfold (← getFVarId l)
    let set ← zs.foldlM (init := ({} : FVarIdSet)) fun s z => return s.insert (← getFVarId z)
    let ctx ← Simp.mkContext { failIfUnchanged := false } #[thms] (← getSimpCongrTheorems)
    let (g?, stats) ← simpTarget g (ctx.setZetaDeltaSet set {})
    let used ← stats.usedTheorems.toArray.filterMapM fun o => match o with | .fvar x => return some (← x.getUserName) | _ => return none
    logInfo m!"used {used}, now {← (g?.mapM fun g => g.getType)}"
    replaceMainGoal g?.toList
/-- info: used [], now p fun x => f (x + (w + 1))
---
info: used [h, N], now p g
---
info: used [h, N], now p g
---
info: used [], now p fun x => f (x + (w + 1))
---
info: used [N], now p fun x => f (x + (w + 1))
---
info: used [h, N], now p g
---
info: used [h], now p g
---
error: unsolved goals
f g : Nat → Nat
p : (Nat → Nat) → Prop
w : Nat
hg : p g
N : Nat := w + 1
h : (fun x => f (x + N)) = g
this✝⁶ this✝⁵ this✝⁴ this✝³ : p fun x => f (x + (w + 1))
this✝² this✝¹ this✝ : p fun x => f (x + N)
this : p fun x => f (x + (w + 1))
⊢ p fun x => f (x + (w + 1)) -/
#guard_msgs in
theorem lists (f : Nat → Nat) (g : Nat → Nat) (p : (Nat → Nat) → Prop) (w : Nat) (hg : p g) : True := by
  let N := w + 1
  have h : (fun x => f (x + N)) = g := by sorry
  have : p fun x => f (x + (w + 1)) := by simp_with h unfolding N seeing; sorry
  have : p fun x => f (x + (w + 1)) := by simp_with h unfolding N seeing N; exact hg
  have : p fun x => f (x + (w + 1)) := by simp_with h unfolding seeing N; exact hg
  have : p fun x => f (x + (w + 1)) := by simp_with h unfolding seeing; sorry
  have : p fun x => f (x + N) := by simp_with h unfolding N seeing; sorry
  have : p fun x => f (x + N) := by simp_with h unfolding seeing N; exact hg
  have : p fun x => f (x + N) := by simp_with h unfolding seeing; exact hg
  have : p fun x => f (x + (w + 1)) := by simp only [h, N]; exact hg
  have : p fun x => f (x + (w + 1)) := by fail_if_success simp only [h]; sorry
  have : p fun x => f (x + (w + 1)) := by simp +zetaDelta only [h]; exact hg
  trivial
/-- `simpAll` with nothing but the local definitions to unfold, as aesop calls it. -/
elab "simp_all_lets" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let mut thms : SimpTheorems := {}
    for d in ← getLCtx do
      if d.isLet then thms := thms.addLetDeclToUnfold d.fvarId
    let (g?, _) ← simpAll g (← Simp.mkContext { maxDischargeDepth := 2 } #[thms] (← getSimpCongrTheorems))
    replaceMainGoal g?.toList
/-- error: Application type mismatch: The argument
  q id
has type
  p id
but is expected to have type
  True
in the application
  Exists.intro id (q id) -/
#guard_msgs in
/-- The hypotheses `x = v` of the definitions become `v = v`, permutations to `simp`. -/
theorem all (f : Nat → Nat → Nat) (p : (Nat → Nat) → Prop) (w : Nat) (q : ∀ g, p g) : ∃ g, p g := by
  let N := w + 1
  have hN : N = w + 1 := rfl
  let g₀ := fun x => f (x + N) (N + x)
  have h₀ : g₀ = fun x => f (x + N) (N + x) := rfl
  let g₁ := fun x => f (g₀ (g₀ x + N)) (g₀ (N + g₀ x))
  have h₁ : g₁ = fun x => f (g₀ (g₀ x + N)) (g₀ (N + g₀ x)) := rfl
  let g₂ := fun x => f (g₁ (g₁ x + N)) (g₁ (N + g₁ x))
  have h₂ : g₂ = fun x => f (g₁ (g₁ x + N)) (g₁ (N + g₁ x)) := rfl
  have q₂ : p g₂ := q g₂
  simp_all_lets
  exact ⟨id, q id⟩
