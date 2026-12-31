/-! A declaration's own universe names, and those its header bound, are known in its header and body, not in what is elaborated after it: termination
measures and proofs, `where finally`, monotonicity proofs. The names of a scope are known in all of them. -/
universe s
def f1.{w} (α : Type w) (n : Nat) : Nat := if h : n = 0 then 0 else f1 α (n - 1)
termination_by (fun (_ : Type w) => n) α
def f2.{w} (α : Type w) (n : Nat) : Nat := if h : n = 0 then 0 else f2 α (n - 1)
termination_by n
decreasing_by have : ∀ _ : Type w, True := fun _ => trivial; omega
def f3 (α : Type s) (n : Nat) : Nat := if h : n = 0 then 0 else f3 α (n - 1)
termination_by (fun (_ : Type s) => n) α
def f4 (α : Type w) (n : Nat) : Nat := if h : n = 0 then 0 else f4 α (n - 1)
termination_by (fun (_ : Type w) => n) α
theorem f5.{w} (α : Type w) (n : Nat) : n = n := by rfl
theorem f6.{w} (α : Type w) : ∃ β : Type w, β = α := ⟨?a, ?b⟩
where finally
  case a => exact (α : Type w)
  case b => rfl
mutual
def g1.{w} (α : Type w) (n : Nat) : Nat := if h : n = 0 then 0 else g2 α (n - 1)
termination_by (fun (_ : Type w) => n) α
def g2.{w} (α : Type w) (n : Nat) : Nat := if h : n = 0 then 0 else g1 α (n - 1)
termination_by n
decreasing_by have : ∀ _ : Type w, True := fun _ => trivial; omega
end
def g3.{w} (α : Type w) (n : Nat) : Nat := go n where
  go (n : Nat) : Nat := if h : n = 0 then 0 else go (n - 1)
  termination_by (fun (_ : Type w) => n) α
  decreasing_by have : ∀ _ : Type w, True := fun _ => trivial; omega
def g4.{w} (α : Type w) (n : Nat) : Nat := if h : n = 0 then 0 else g4 α (n - 1)
termination_by structural (fun (_ : Type w) => n) α
@[simp] def g5.{w} (α : Type w) (x : Option α) : Option α := x.bind fun y => some y
def g6.{w} (α : Type w) (x : Nat) : Option α := do
  if x = 0 then none else g6 α (x - 1)
partial_fixpoint monotonicity fun (_ : Type w) => by exact foo
instance g7.{w} (α : Type w) : Inhabited (Option α) where
  default := (none : Option (α : Type w))
/-! A name that a body made is not known in the next body or header. -/
mutual
def h1 (α : Type s) : Prop := ∃ β : Type _, Nonempty (β → α)
def h2 (α : Type s) : Prop := ∃ β : Type u_1, Nonempty (β → α)
end
theorem h3 (α : Type s) : (∃ β : Type _, Nonempty (β → α)) → True := fun _ => trivial
theorem h4 (α : Type s) : (∃ β : Type u_1, Nonempty (β → α)) → True := fun _ => trivial
axiom a1.{w} (α : Type w) : ∃ β : Type w, Nonempty (β → α)
example (α : Type w) : True := trivial
axiom a2.{t} : (α : Type t) → α → (β : Type _) → Nonempty (β → α)
instance : Inhabited (Type t) := ⟨PUnit⟩
instance : Inhabited (Type t → Type t) := ⟨id⟩
notation "𝕋" => Type s
example (α : 𝕋) : True := trivial
#check @a2
#check @h1
#check @h2
