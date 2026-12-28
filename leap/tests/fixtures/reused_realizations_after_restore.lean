import Lean
/-! Lemmas that an earlier proof realized, used by tactics that go back: a restored state has to forget them. -/
open Lean Elab Tactic

/-- Run the tactic and take back what it did. -/
elab "attempt " t:tactic : tactic => do
  let saved ← saveState
  evalTactic t
  saved.restore

def f (n : Nat) : Nat := n + 1
theorem f_ne (n : Nat) : ¬ f n = 0 := by simp only [f]; exact Nat.succ_ne_zero n

theorem again (n : Nat) (h : f n = 0) : False := by
  attempt simp only [f] at h
  attempt simp only [f] at h
  simp only [f_ne] at h

theorem once (n : Nat) (h : f n = 0) : False := by
  attempt simp only [f] at h
  simp only [f_ne] at h

theorem kept (n : Nat) (h : f n = 0) : False := by
  simp only [f_ne] at h

def g (n : Nat) : Nat := n + 2
theorem own (n : Nat) (h : f n = 0) : g n = n + 2 := by
  attempt simp only [g]
  attempt simp only [g]
  attempt simp only [f] at h
  simp only [f_ne] at h

/-- The lemmas of an earlier proof, reused in one that goes back in Lean's own `first` and in the tactic above. -/
theorem mixed (n : Nat) (h : f n = 0) : False := by
  first | (simp only [f] at h; fail) | skip
  attempt simp only [f] at h
  simp only [f] at h
  exact Nat.succ_ne_zero n h
