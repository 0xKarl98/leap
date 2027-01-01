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

-- `outParam` is a definition like another one, and is unfolded while it is reducible.
def outClass (_ : outParam (Inhabited Nat)) : Nat := 0
def outProp (p : outParam Prop) (_ : p) : Nat := 0
def outInside (_ : ∀ α : outParam Type, α → α) : Nat := 0

run_meta do
  let ask : MetaM Unit := do
    for (f, n) in [(mkConst ``outClass, 1), (mkConst ``outProp, 2), (mkConst ``outInside, 1), (.const ``Membership.mem [.one, .one], 5)] do
      -- Where `outParam` is stuck, the type of `outInside`'s argument isn't one.
      logInfo m!"{← try kinds f n catch e => e.toMessageData.toString <&> (·)}"
  let plain ← getEnv
  ask
  setReducibilityStatus ``outParam .irreducible
  ask
  setReducibilityStatus ``outParam .semireducible
  ask
  setEnv plain
  ask
  withCanUnfoldPred (fun cfg info => if info.name == ``outParam then pure false else canUnfoldDefault cfg info) ask
  ask

-- Kinds read off a type: arguments that depend on earlier ones, projections, classes as explicit arguments, propositions.
structure Carried where
  Elem : Type
  Rel : Elem → Elem → Prop
  Over : Type → Type
  Holds : Prop

inductive Pairs (α : Sort u) (β : Sort v) : Sort (max 1 u v) where
  | mk : α → β → Pairs α β

def elements (C : Carried) (x y : C.Elem) (_ : C.Rel x y) (_ : C.Over Nat) (_ : C.Holds) : C.Elem := if true then x else y
def explicitly (α : Type) (_ : Inhabited α) (_ : α → Inhabited α) (p : Prop) (_ : p) (q : α → Prop) (_ : ∀ a, q a) (a : α) : α := a
def paired (α : Sort u) (β : α → Sort v) (_ : Pairs α Nat) (_ : ∀ a, β a) (n : Nat) (_ : Fin n) (_ : n < 3) : Nat := n

run_meta do
  for (f, n) in [(``elements, 6), (``explicitly, 8), (``paired, 7), (``Membership.mem, 5), (``GetElem?.getElem?, 7)] do
    let info ← getConstInfo f
    for u in [Level.zero, Level.one, .param `w] do
      logInfo m!"{f} {u} {← kinds (.const f (info.levelParams.map fun _ => u)) n}"

-- A sixteenth of the constants of `Init`, `Std` and `Lean` that have a name of their own, each with all its arguments.
run_meta do
  let env ← getEnv
  let sample := env.constants.fold (init := #[]) fun (ns : Array (Name × ConstantInfo)) n info =>
    if hash n % 16 == 0 && !n.isInternalDetail then ns.push (n, info) else ns
  let mut count : Nat := 0
  let mut sum : UInt64 := 0
  for (n, info) in sample do
    let ks ← getPatternArgKinds (.const n (info.levelParams.map .param)) info.type.getForallBinderNames.length
    count := count + ks.size
    sum := sum + mixHash (hash n) (hash (toString (repr ks)))
  logInfo m!"{count} {sum}"
