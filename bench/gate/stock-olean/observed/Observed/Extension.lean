module

public meta import Lean.Elab.Command

/-! What an importer can read besides declarations: an extension of the project's own, whose entries have a hidden name and look like one
of Lean's terms, marks in a term, and the names of its hidden binders. -/

public meta section

namespace Observed

inductive Entry where
  | a | b | c | d | e | f
  | key (name : Lean.Name) (x y : Nat)

initialize entries : Lean.SimplePersistentEnvExtension Entry (Array Entry) ←
  Lean.registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun imported => imported.foldl (· ++ ·) #[]
  }

elab "store_key " k:num : command =>
  Lean.modifyEnv (entries.addEntry · (.key (Lean.addMacroScope `Observed `x k.getNat) 1 2))

elab "stored_key " k:num : term => do
  let name := Lean.addMacroScope `Observed `x k.getNat
  let found := (entries.getState (← Lean.getEnv)).any fun | .key n _ _ => n == name | _ => false
  return Lean.mkNatLit (if found then 1 else 0)

/-- `17`, marked. -/
elab "marked" : term => return Lean.mkAnnotation `observed.mark (Lean.mkNatLit 17)

elab "is_marked " n:ident : term => do
  let info ← Lean.getConstInfo (← Lean.resolveGlobalConstNoOverload n)
  return Lean.mkNatLit (if info.value?.any (·.isMData) then 1 else 0)

/-- `fun x✝ x✝ => 0`, the binders' names hidden with these two numbers. -/
elab "hidden_binders " k:num l:num : term =>
  let nat := Lean.mkConst ``Nat
  let binder (k : Lean.TSyntax `num) (body : Lean.Expr) := Lean.mkLambda (Lean.addMacroScope `Observed `x k.getNat) .default nat body
  return binder k (binder l (Lean.mkNatLit 0))

elab "same_binders " n:ident : term => do
  let info ← Lean.getConstInfo (← Lean.resolveGlobalConstNoOverload n)
  let some (.lam x _ (.lam y ..) _) := info.value? | Lean.throwError "no two binders"
  return Lean.mkNatLit (if x == y then 1 else 0)

end Observed
