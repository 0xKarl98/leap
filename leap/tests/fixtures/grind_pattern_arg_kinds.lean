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
