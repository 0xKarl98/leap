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
/-- info: @Q.chainFree.eq_4 : ∀ {T : Type} (x x_1 : Nat) (x_2 : Fin x_1 → Bool) (x_3 : List Nat) (φ : G T x x_2)
  (q : Q T x x_1 x_2 x_3) (hφ : OK x_3 φ),
  (∀ (φ : G T x x_2) (a : Q T x x_1 x_2 x_3) (hφ : OK x_3 φ), q = Q.Sel φ a hφ → False) →
    (Q.Sel φ q hφ).chainFree = q.chainFree -/
#guard_msgs in
#check @Q.chainFree.eq_4
/-- info: @Q.chainFree.match_1.eq_4 : ∀ {T : Type}
  (motive : (x x_1 : Nat) → (x_2 : Fin x_1 → Bool) → (x_3 : List Nat) → Q T x x_1 x_2 x_3 → Sort u_1) (c n : Nat)
  (x : Fin n → Bool) (x_1 : List Nat) (φ : G T c x) (q : Q T c n x x_1) (hφ : OK x_1 φ)
  (h_1 : (c n : Nat) → motive c n (all n) [] (Q.Rel n))
  (h_2 : (c head : Nat) → (x : Fin head → Bool) → motive c head x [head] (Q.Hole head x))
  (h_3 :
    (c n : Nat) →
      (x : Fin n → Bool) →
        (x_2 : List Nat) →
          (φ φ_1 : G T c x) →
            (a : Q T c n x x_2) →
              (hφ : OK x_2 φ_1) → (hφ_1 : OK x_2 φ) → motive c n x x_2 (Q.Sel φ (Q.Sel φ_1 a hφ) hφ_1))
  (h_4 :
    (c n : Nat) →
      (x : Fin n → Bool) →
        (x_2 : List Nat) → (φ : G T c x) → (q : Q T c n x x_2) → (hφ : OK x_2 φ) → motive c n x x_2 (Q.Sel φ q hφ))
  (h_5 : (c n : Nat) → (q : Q T c n (all n)) → motive c n (all n) [] q.Dedup),
  (∀ (φ : G T c x) (a : Q T c n x x_1) (hφ : OK x_1 φ), q = Q.Sel φ a hφ → False) →
    (match c, n, x, x_1, Q.Sel φ q hφ with
      | c, n, .(all n), .([]), Q.Rel .(n) => h_1 c n
      | c, head, x, .([head]), Q.Hole .(head) .(x) => h_2 c head x
      | c, n, x, x_3, Q.Sel φ (Q.Sel φ_1 a hφ) hφ_1 => h_3 c n x x_3 φ φ_1 a hφ hφ_1
      | c, n, x, x_3, Q.Sel φ q hφ => h_4 c n x x_3 φ q hφ
      | c, n, .(all n), .([]), q.Dedup => h_5 c n q) =
      h_4 c n x x_1 φ q hφ -/
#guard_msgs in
#check @Q.chainFree.match_1.eq_4
inductive P : (n : Nat) → (Fin n → Bool) → Type where
  | r (n) : P n (all n)
  | s {n : Nat} {κ : Fin n → Bool} (φ : G Nat 0 κ) : P n κ → P n κ
def P.cf : {n : Nat} → {κ : Fin n → Bool} → P n κ → Prop
  | _, _, .r _ => True
  | _, _, .s _ (.s _ _) => False
  | _, _, .s _ q => q.cf
/-- info: P.cf.eq_3 : ∀ (x : Nat) (x_1 : Fin x → Bool) (φ : G Nat 0 x_1) (q : P x x_1),
  (∀ (φ : G Nat 0 x_1) (a : P x x_1), q = P.s φ a → False) → (P.s φ q).cf = q.cf -/
#guard_msgs in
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
/-- info: R.f.eq_2 : ∀ (x : Nat) (x_1 : Fin x → Bool) (x_2 : (i : Fin x) → x_1 i = true → Nat) (p q p_1 q_1 : R x x_1 x_2),
  (∀ (i : Fin x) (h : x_1 i = true) (p_2 q : R x x_1 x_2), p = R.a i h → q_1 = p_2.b q → False) →
    (p.b q).f (p_1.b q_1) = 1 -/
#guard_msgs in
#check @R.f.eq_2
/-- info: R.f.eq_4 : ∀ (x : Nat) (x_1 : Fin x → Bool) (x_2 : (i : Fin x) → x_1 i = true → Nat) (x_3 x_4 : R x x_1 x_2),
  (∀ (i : Fin x) (h : x_1 i = true) (q p p_1 q_1 : R x x_1 x_2), x_3 = (R.a i h).b q → x_4 = p.b (p_1.b q_1) → False) →
    (∀ (p q p_1 q_1 : R x x_1 x_2), x_3 = p.b q → x_4 = p_1.b q_1 → False) →
      (∀ (i : Fin x) (h : x_1 i = true) (p q : R x x_1 x_2), x_3 = R.a i h → x_4 = p.b q → False) → x_3.f x_4 = 2 -/
#guard_msgs in
#check @R.f.eq_4
