import Lean
open Lean Elab Term

/-! An elaborator that gives out a local variable of its own: the kernel refuses each definition whose value has it, a
recursive one before or in place of its own errors. -/

/-- `id x` for a variable `x` that nobody else has. -/
elab "leaked" : term =>
  Meta.withLocalDeclD `x (mkConst ``Nat) fun x => return mkApp2 (mkConst ``id [1]) (mkConst ``Nat) x

def value : Nat := leaked
theorem proof : 1 = 1 := (fun _ => rfl) leaked
instance inst : Inhabited Nat := ⟨leaked⟩
example : Nat := leaked

def structural : Nat → Nat
  | 0 => leaked
  | n + 1 => structural n

def wellFounded (n : Nat) : Nat := if h : 0 < n then wellFounded (n / 2) else leaked
termination_by n
decreasing_by omega

partial def loops (n : Nat) : Nat := loops (n + leaked)

mutual
def left : Nat → Nat
  | 0 => leaked
  | n + 1 => right n
def right : Nat → Nat
  | 0 => 0
  | n + 1 => left n
end

def withLetRec (n : Nat) : Nat :=
  let rec go : Nat → Nat
    | 0 => leaked
    | n + 1 => go n
  go n

section
variable (n : Nat)
elab "byAux" : term => do
  let rec f : Nat → Nat
    | 0 => n
    | Nat.succ k => f k + 1
  return mkNatLit (f 3)
end

example : value = value := rfl
