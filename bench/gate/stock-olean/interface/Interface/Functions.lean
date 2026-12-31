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

/-- Its proof depends on the list before it: `simp` rewrites the list with `pick.congr_simp`, whose binders are implicit too. -/
@[expose] def pick {α : Type u} [DecidableEq α] (xs : List α) (h : xs ≠ []) : α := xs.head h

theorem pick_append_nil {α : Type u} [DecidableEq α] (xs : List α) (h : xs ++ [] ≠ []) :
    pick (xs ++ []) h = pick xs (by simpa using h) := by
  simp only [List.append_nil]

theorem tries_done (x : α) : (Outcome.done x).tries = 0 := by simp [Outcome.tries]

theorem classify_zero (n : Nat) : classify 0 n [] = 0 := by simp [classify]

theorem classify_le (m n : Nat) : classify m n [] ≤ m + 7 := by
  unfold classify; split <;> simp_all <;> omega

theorem halve_small (n : Nat) (h : n < 2) : halve n = n := by rw [halve]; simp [h]

def ignore {α : Type u} {β : Type v} (_ : α → β) : Nat := 0

/-- The type of the pairs comes from the pattern alone, whose syntax stock's build keeps marked in it. -/
@[expose] def ignorePairs {α : Type u} {β : Type v} (f : α → β → Nat) : Nat := ignore (fun (a, b) => f a b)

end Interface
