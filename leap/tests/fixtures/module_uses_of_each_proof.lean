import Lean

/-! Each proof is elaborated in its own branch of the environment, so Lean code that records a module use in one
(`recordExtraModUseCore`) does not see what an earlier proof recorded, and records it again. What the command itself
recorded, each later proof sees. -/

open Lean Elab Tactic Command Meta

/-- The recorded uses of `modules`, oldest first, and how often each was recorded in a row. -/
unsafe def showUsesImpl (modules : List Name) : CoreM Unit := do
  for ext in (← persistentEnvExtensionsRef.get) do
    if ext.name.toString.endsWith "extraModUses" then
      let env ← getEnv
      let entries : Array ExtraModUse := unsafeCast (ext.exportEntriesFn env (ext.getState env)).private
      let mut lines : Array (String × Nat) := #[]
      for e in entries do
        unless modules.contains e.module do continue
        let line := s!"{e.module} {e.isExported} {e.isMeta}"
        if let some (last, n) := lines.back? then
          if last == line then
            lines := lines.pop.push (line, n + 1)
            continue
        lines := lines.push (line, 1)
      logInfo ("\n".intercalate (lines.map fun (line, n) => s!"{n} {line}").toList)
@[implemented_by showUsesImpl] opaque showUses (modules : List Name) : CoreM Unit

theorem grind₁ (a b : Nat) (h : a < b) : ¬ (b ≤ a) := by grind
theorem grind₂ (a b : Nat) (h : a < b) : ¬ (b ≤ a) := by grind
theorem grind₃ (a c : Nat) (h : a < c) : ¬ (c ≤ a) := by grind
/-- info: 3 Init.Grind.Norm false false -/
#guard_msgs in
#eval showUses [`Init.Grind.Norm]

def f : Nat → Nat
  | 0 => 1
  | n + 1 => n + 2

theorem pattern₁ : f 0 = 1 := by grind [f]
theorem pattern₂ : f 3 = 4 := by grind [f]
/-- info: 2 Init.Data.Nat.Basic false false -/
#guard_msgs in
#eval showUses [`Init.Data.Nat.Basic]

elab "uses " x:ident : tactic => do recordExtraModUseFromDecl (isMeta := false) x.getId

/-- Twice in one proof is once. -/
theorem tactic₁ : True := by uses List.length_map; uses List.length_map; trivial
theorem tactic₂ : True := by uses List.length_map; trivial
/-- info: 2 Init.Data.List.Lemmas false false -/
#guard_msgs in
#eval showUses [`Init.Data.List.Lemmas]

-- What a proof recorded, the commands after it do not see.
run_cmd liftCoreM <| recordExtraModUseFromDecl (isMeta := false) `List.length_map
-- And now each proof sees it.
theorem tactic₃ : True := by uses List.length_map; trivial
run_cmd liftCoreM <| recordExtraModUseFromDecl (isMeta := false) `List.length_map
/-- info: 3 Init.Data.List.Lemmas false false -/
#guard_msgs in
#eval showUses [`Init.Data.List.Lemmas]

/-- A proof inside a definition is no branch of its own. -/
def inside₁ : { n : Nat // n = n } := ⟨0, by uses Array.size_map; trivial⟩
def inside₂ : { n : Nat // n = n } := ⟨0, by uses Array.size_map; trivial⟩
/-- info: 1 Init.Data.Array.Lemmas false false -/
#guard_msgs in
#eval showUses [`Init.Data.Array.Lemmas]

/-- The proof's environment before it recorded a use, with those of the one after it copied to it, twice. -/
elab "copies " x:ident : tactic => do
  let before ← getEnv
  recordExtraModUseFromDecl (isMeta := false) x.getId
  let after ← getEnv
  setEnv (copyExtraModUses after (copyExtraModUses after before))

theorem copied₁ : True := by copies Option.map_map; trivial
theorem copied₂ : True := by copies Option.map_map; uses Option.map_map; trivial
/-- info: 2 Init.Data.Option.Lemmas false false -/
#guard_msgs in
#eval showUses [`Init.Data.Option.Lemmas]
