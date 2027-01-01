import Lean
-- The kinds of a function's arguments in grind patterns follow the environment, the transparency and the universe levels they are asked in.
open Lean Meta Grind NormalizePattern

structure Carrier (α : Type) where
  val : α

def Step := Nat → Nat

def pick (α : Type) (_ : Carrier α) (a : α) : α := a
def next : Step := Nat.succ
def sorted (α : Sort u) (a : α) : α := a

def kinds (f : Expr) (n : Nat) : MetaM Format := return repr (← getPatternArgKinds f n)

run_meta do
  let pick := mkConst ``pick
  let plain ← getEnv
  let ask : MetaM Unit := do logInfo m!"{← kinds pick 3} {← kinds pick 2} {← kinds pick 3}"
  ask
  setEnv (← ofExcept (addClass plain ``Carrier))
  ask
  setEnv plain
  ask

run_meta do
  let next := mkConst ``next
  let ask : MetaM Unit := do
    logInfo m!"{← withReducible (kinds next 1)} {← kinds next 1} {← withReducible (kinds next 1)}"
  ask
  let plain ← getEnv
  setReducibilityStatus ``Step .reducible
  ask
  setEnv plain
  ask

run_meta do
  for u in [Level.zero, Level.one, Level.zero] do
    logInfo m!"{← kinds (mkConst ``sorted [u]) 2}"
  let u ← mkFreshLevelMVar
  logInfo m!"{← kinds (mkConst ``sorted [u]) 2}"
  discard <| isLevelDefEq u Level.zero
  logInfo m!"{← kinds (mkConst ``sorted [u]) 2}"

-- What a type reduces to depends on options that are no part of the configuration, and a refusal to compute a large power warns.
axiom power : Nat.casesOn (motive := fun _ => Type) (Nat.pow (nat_lit 2) (nat_lit 3)) Nat (fun _ => Nat → Nat)
axiom shift : Nat.casesOn (motive := fun _ => Type) (Nat.shiftLeft (nat_lit 2) (nat_lit 3)) Nat (fun _ => Nat → Nat)

run_meta do
  for f in [``power, ``shift] do
    for limit in ([256, 1, 256] : List Nat) do
      let k ← withFreshCache <| withOptions (fun o => (o.set `exponentiation.threshold limit).set `shiftLeft.threshold limit) <|
        withReducible <| getPatternArgKinds (mkConst f) 1
      logInfo m!"{f} {limit} {repr k}"

-- Kinds read off a type: arguments that depend on earlier ones, projections, classes as explicit arguments, propositions.
structure Carried where
  Elem : Type
  Rel : Elem → Elem → Prop
  Level : Sort u → Type

inductive Pairs (α : Sort u) (β : Sort v) : Sort (max 1 u v) where
  | mk : α → β → Pairs α β

def elements (C : Carried) (x y : C.Elem) (r : C.Rel x y) (l : C.Level Nat) (s : C.Level (x = y)) : C.Elem := x
def explicitly (α : Type) (i : Inhabited α) (_ : α → Inhabited α) (p : Prop) (h : p) (q : α → Prop) (_ : ∀ a, q a) (a : α) : α := a
def paired (α : Sort u) (β : α → Sort v) (x : Pairs α Nat) (f : ∀ a, β a) (n : Nat) (_ : Fin n) (_ : n < 3) : Nat := n

run_meta do
  for (f, n) in [(``elements, 6), (``explicitly, 8), (``paired, 7), (``Membership.mem, 5), (``GetElem?.getElem?, 7)] do
    let info ← getConstInfo f
    for u in [Level.zero, Level.one, .param `w] do
      logInfo m!"{f} {u} {← kinds (.const f (info.levelParams.map fun _ => u)) n}"

-- A sixteenth of the constants of `Init`, `Std` and `Lean`, each with all its arguments.
run_meta do
  let env ← getEnv
  let sample := env.constants.fold (init := #[]) fun (ns : Array (Name × ConstantInfo)) n info => if hash n % 16 == 0 then ns.push (n, info) else ns
  let mut count : Nat := 0
  let mut sum : UInt64 := 0
  for (n, info) in sample do
    let ks ← getPatternArgKinds (.const n (info.levelParams.map .param)) info.type.getForallBinderNames.length
    count := count + ks.size
    sum := sum + mixHash (hash n) (hash (toString (repr ks)))
  logInfo m!"{count} {sum}"
