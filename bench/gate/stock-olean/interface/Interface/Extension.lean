module

public meta import Lean.Elab.Command

/-! An extension of the project's own, whose entries have a hidden name and look like one of Lean's terms. -/

public meta section

namespace Interface

inductive Entry where
  | a | b | c | d | e | f
  | key (name : Lean.Name) (x y : Nat)

initialize entries : Lean.SimplePersistentEnvExtension Entry (Array Entry) ←
  Lean.registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun imported => imported.foldl (· ++ ·) #[]
  }

elab "store_key " k:num : command =>
  Lean.modifyEnv (entries.addEntry · (.key (Lean.addMacroScope `Interface `x k.getNat) 1 2))

elab "stored_key " k:num : term => do
  let name := Lean.addMacroScope `Interface `x k.getNat
  let found := (entries.getState (← Lean.getEnv)).any fun | .key n _ _ => n == name | _ => false
  return Lean.mkNatLit (if found then 1 else 0)

end Interface
