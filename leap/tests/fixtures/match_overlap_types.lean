/-! Overlapping patterns on families whose later parameters depend on earlier ones: the hypothesis that an earlier alternative doesn't match is
about the parameters of the later one. -/
inductive G (T : Type) (c : Nat) {n : Nat} (κ : Fin n → Bool) where | g (t : T)
def OK (l : List Nat) {T : Type} {c n : Nat} {κ : Fin n → Bool} (_φ : G T c κ) : Prop := match l with | [] => True | _ :: _ => False
def all (n : Nat) : Fin n → Bool := fun _ => true
inductive Q (T : Type) : (c n : Nat) → (Fin n → Bool) → (l : List Nat := []) → Type where
  | Rel : {c : Nat} → (n : Nat) → Q T c n (all n)
  | Hole : {c : Nat} → (n : Nat) → (κ : Fin n → Bool := all n) → Q T c n κ [n]
  | Sel : {c n : Nat} → {κ : Fin n → Bool} → {l : List Nat} → (φ : G T c κ) → Q T c n κ l → (hφ : OK l φ) → Q T c n κ l
  | Dedup : {c n : Nat} → Q T c n (all n) → Q T c n (all n)
def Q.chainFree : {c n : Nat} → {κ : Fin n → Bool} → {l : List Nat} → Q T c n κ l → Prop
  | _, _, _, _, .Rel _ => True
  | _, _, _, _, .Hole _ _ => True
  | _, _, _, _, .Sel _ (.Sel _ _ _) _ => False
  | _, _, _, _, .Sel _ q _ => q.chainFree
  | _, _, _, _, .Dedup q => q.chainFree
theorem Q.sel_rel (φ : G T c (all n)) (h : OK [] φ) : (Q.Sel φ (.Rel n) h).chainFree := by simp [Q.chainFree]
theorem Q.sel_dedup (φ : G T c (all n)) (h : OK [] φ) (q : Q T c n (all n)) (hq : q.chainFree) : (Q.Sel φ (.Dedup q) h).chainFree := by simp_all [Q.chainFree]
#check @Q.chainFree.eq_4
#check @Q.chainFree.match_1.eq_4
inductive P : (n : Nat) → (Fin n → Bool) → Type where
  | r (n) : P n (all n)
  | s {n : Nat} {κ : Fin n → Bool} (φ : G Nat 0 κ) : P n κ → P n κ
def P.cf : {n : Nat} → {κ : Fin n → Bool} → P n κ → Prop
  | _, _, .r _ => True
  | _, _, .s _ (.s _ _) => False
  | _, _, .s _ q => q.cf
#check @P.cf.eq_3
theorem P.x (φ : G Nat 0 (all n)) : (P.s φ (.r n)).cf := by simp [P.cf]
theorem P.y (φ ψ : G Nat 0 (all n)) (q : P n (all n)) : ¬ (P.s φ (.s ψ q)).cf := by simp [P.cf]
/-- Three dependent parameters, two of them replaced. -/
inductive R : (n : Nat) → (κ : Fin n → Bool) → (v : (i : Fin n) → κ i = true → Nat) → Type where
  | a {n : Nat} {κ : Fin n → Bool} {v : (i : Fin n) → κ i = true → Nat} (i : Fin n) (h : κ i = true) : R n κ v
  | b {n : Nat} {κ : Fin n → Bool} {v : (i : Fin n) → κ i = true → Nat} (p q : R n κ v) : R n κ v
def R.f : {n : Nat} → {κ : Fin n → Bool} → {v : (i : Fin n) → κ i = true → Nat} → R n κ v → R n κ v → Nat
  | _, _, _, .b (.a _ _) _, .b _ (.b _ _) => 0
  | _, _, _, .b _ _, .b _ _ => 1
  | _, _, _, .a _ _, .b _ _ => 3
  | _, _, _, _, _ => 2
#check @R.f.eq_2
#check @R.f.eq_4
