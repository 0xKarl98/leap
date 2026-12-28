module
public meta import Lean.Elab.Command
meta section

-- A linter that reads the info trees of every command, each in the environment that it was recorded in.

open Lean Elab Command

initialize addLinter { run := fun _ => do for tree in ← getInfoTrees do discard tree.format }
