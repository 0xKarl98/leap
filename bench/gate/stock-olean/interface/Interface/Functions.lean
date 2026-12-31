module

public import Interface.Data

/-! Functions whose equation theorems, matchers and splitters are made and exported here. -/

public section

namespace Interface

@[expose] def Outcome.tries : Outcome α → Nat
  | .done _ => 0
  | .failed _ => 1
  | .again next n => next.tries + n

@[expose] def classify : Nat → Nat → List Nat → Nat
  | 0, _, [] => 0
  | 0, n + 1, _ :: _ => n
  | m + 1, 0, _ => m
  | _, _, x :: _ => x
  | _, _, _ => 7

@[expose] def halve (n : Nat) : Nat :=
  if h : n < 2 then n else halve (n / 2)
termination_by n
decreasing_by omega

theorem tries_done (x : α) : (Outcome.done x).tries = 0 := by simp [Outcome.tries]

theorem classify_zero (n : Nat) : classify 0 n [] = 0 := by simp [classify]

theorem classify_le (m n : Nat) : classify m n [] ≤ m + 7 := by
  unfold classify; split <;> simp_all <;> omega

theorem halve_small (n : Nat) (h : n < 2) : halve n = n := by rw [halve]; simp [h]

end Interface
