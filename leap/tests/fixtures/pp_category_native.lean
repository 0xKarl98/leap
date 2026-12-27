import Lean

/-! Native `ppCategory` / `parenthesizeCategory` / `formatCategory` parity against stock Lean:
covers `ppExpr`, `ppTerm`, `parenthesizeTerm`, `formatTerm`, `ppExprWithInfos` (including large
`SubExpr.Pos` tags), options (`pp.parens`, `pp.unicode`, `pp.oneline`, `pp.sanitizeNames`,
`format.indent`, `trace.PrettyPrinter.*`), and fallback on custom `@[parenthesizer]` / `@[formatter]`
attributes. -/

open Lean PrettyPrinter Meta

private def sampleDecls : Array Name := #[
  ``Nat.add_assoc,
  ``Nat.mul_add,
  ``List.map_append,
  ``List.foldl_cons,
  ``Array.map_push,
  ``Option.bind_assoc
]

private def ppWithOpts (opts : Options) (e : Expr) (width : Nat := 80) : MetaM String :=
  withOptions (fun _ => opts) do
    let fmt ← PrettyPrinter.ppExpr e
    return fmt.pretty width

#eval show MetaM Unit from do
  for n in sampleDecls do
    let info ← getConstInfo n
    let ty := info.type
    let sDefault ← ppWithOpts {} ty 80
    let sNarrow ← ppWithOpts {} ty 40
    let sParens ← ppWithOpts (Options.empty.setBool `pp.parens true) ty 80
    let sAscii ← ppWithOpts (Options.empty.setBool `pp.unicode false) ty 80
    let sOneline ← ppWithOpts (Options.empty.setBool `pp.oneline true) ty 80
    let sNoSanitize ← ppWithOpts (Options.empty.setBool `pp.sanitizeNames false) ty 80
    let sIndent4 ← ppWithOpts (Options.empty.set `format.indent (4 : Nat)) ty 40
    IO.println s!"{n}|def={sDefault}|w40={sNarrow}|par={sParens}|asc={sAscii}|one={sOneline}|nosan={sNoSanitize}|ind4={sIndent4}"

-- Verify `ppExprWithInfos` preserves deep `SubExpr.Pos` tags (> 2^32) identically to stock.
private def deepNestedType (depth : Nat) : Expr :=
  match depth with
  | 0 => mkConst ``Nat
  | k + 1 => mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (deepNestedType k)

private def collectTags : Format → Array Nat
  | .tag n f => #[n] ++ collectTags f
  | .nest _ f => collectTags f
  | .append f₁ f₂ => collectTags f₁ ++ collectTags f₂
  | .group f _ => collectTags f
  | _ => #[]

#eval show MetaM Unit from do
  let e := deepNestedType 40
  let wf ← PrettyPrinter.ppExprWithInfos e
  let tags := collectTags wf.fmt
  let maxTag := tags.foldl max 0
  IO.println s!"deep_tags count={tags.size} gt_u32={decide (maxTag > UInt32.size)} max={maxTag} text_len={wf.fmt.pretty.length}"

-- Custom syntax with custom `@[parenthesizer]` and `@[formatter]` must bypass the native fast path
-- and match stock Lean's output verbatim.
syntax (name := customPPNode) "my_custom_pp " term : term

@[parenthesizer customPPNode]
def customPPNode.parenthesizer : Parenthesizer := do
  Parenthesizer.visitArgs do
    Parenthesizer.parenthesizeCategoryCore `term 0
    Parenthesizer.visitToken

@[formatter customPPNode]
def customPPNode.formatter : Formatter := do
  Formatter.concat do
    Formatter.visitArgs do
      Formatter.push ")"
      Formatter.categoryFormatterCore `term
      Syntax.MonadTraverser.goLeft
      Formatter.push "CUSTOM("

#eval show Elab.Command.CommandElabM Unit from do
  let stx : TSyntax `term ← `(my_custom_pp (1 + 2))
  let fmt ← Elab.Command.liftCoreM <| ppTerm stx
  IO.println s!"custom_pp={fmt.pretty}"

-- `trace.PrettyPrinter.format` enabled must still emit traces identically to stock.
#eval show MetaM Unit from do
  let opts := Options.empty.setBool `trace.PrettyPrinter.format true
  let hasTrace ← withOptions (fun _ => opts) do
    let old ← getTraceState
    setTraceState {}
    let _ ← PrettyPrinter.ppExpr (← getConstInfo ``Nat.add_comm).type
    let n := (← getTraceState).traces.size
    setTraceState old
    return decide (n > 0)
  IO.println s!"format_trace={hasTrace}"
