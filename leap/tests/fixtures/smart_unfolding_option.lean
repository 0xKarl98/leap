import Lean
/-! `smartUnfolding` applies to what a declaration elaborates: from a command, in a term, in a tactic, and for one declaration. -/
def f (o : Nat) (xs : List Nat) : Nat := match xs with | [] => 0 | _ :: r => f o r
inductive T | leaf | node (l r : T)
def T.size (k : Nat) : T → Nat | leaf => 0 | node l r => l.size k + r.size k

example (n m : Nat) : f n = f m := by first | rfl | (set_option smartUnfolding false in rfl)
example (n m : Nat) : f n = f m := set_option smartUnfolding false in rfl
set_option smartUnfolding false in
example (n m : Nat) : f n = f m := rfl
example (n m : Nat) : f n = f m ∧ f n = f m := ⟨set_option smartUnfolding false in rfl, rfl⟩
example (n m : Nat) : f n = f m ∧ f n = f m := by constructor; (set_option smartUnfolding false in rfl); rfl
set_option smartUnfolding false in
theorem inner (n m : Nat) : f n = f m := by set_option smartUnfolding true in rfl
open Lean Meta in
run_meta
  withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `m (mkConst ``Nat) fun m => do
    let c := isDefEq (mkApp (mkConst ``f) n) (mkApp (mkConst ``f) m)
    logInfo m!"{← c} {← withOptions (smartUnfolding.set · false) c} {← c}"

section
set_option smartUnfolding false
example (n m : Nat) : f n = f m := by rfl
example (n m : Nat) : f n = f m := rfl
example (n m : Nat) : f n = f m := by with_unfolding_all rfl
example (n m : Nat) : f n = f m := by apply rfl
example (n m : Nat) (xs) : f n xs = f m xs := by apply Eq.refl
example (n m : Nat) (xs) (h : f n xs = 1) : f m xs = 1 := by with_unfolding_all assumption
example (n m : Nat) (xs) (h : f n xs = 1) : f m xs = 1 := by simpa using h
example (n m : Nat) (xs) (h : f n xs = 1) : f m xs = 1 := h
theorem size_rfl (x y) : T.size 0 (.node x y) = T.size 0 x + T.size 0 y := rfl
theorem size_simp (x y) : T.size 0 (.node x y) = T.size 0 x + T.size 0 y := by simp [T.size]
theorem size_rw (x y) : T.size 0 (.node x y) = T.size 0 x + T.size 0 y := by rw [T.size]
example (x y) : T.size 0 (.node x y) = T.size 0 x + T.size 0 y := by dsimp [T.size]
example (g : (T → Nat) → Nat) (h : T.size 0 = T.size 1) : g (T.size 0) = g (T.size 1) := by simp [T.size]
def g (k : Nat) : T → Nat | .leaf => 0 | .node l r => g k l + g k r
example (x y) : g 0 (.node x y) = g 1 (.node x y) := by
  show g _ _ = _
  exact rfl
#reduce fun x => g 0 (.node x .leaf)
class C (n : Nat) where x : Nat
instance : C (T.size 0 .leaf) := ⟨1⟩
#synth C 0
example : C (T.size 5 .leaf) := inferInstance
end
example (n m : Nat) : f n = f m := rfl
example (x y) : g 0 (.node x y) = g 1 (.node x y) := by simp [g]
#synth C 0
