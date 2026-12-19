import CnLaw.Syntax.Article
import CnLaw.Kernel.RulePair

/-! Compile the explicitly marked part of a realized clause tree.
A lexical spelling, review sentence or mere grammatical edge is not an executable condition. -/
namespace CnLaw.Syntax

open CnLaw.Organization

inductive ConditionError where
  | missingRoot | missingOperand | ungroupedOperands | nonLeafOperand
  | unresolvedInput (key : Lean.Name) | duplicateInput
  deriving DecidableEq, Repr

/-- A source fact may be evaluated against any evidence context. Missing facts stay unknown. -/
structure CompiledCondition (Facts : Type) where
  evaluate : Facts → FactStatus
  inputs : List Lean.Name

private def combineCondition (group : ConditionGrouping)
    (first : CompiledCondition Facts) (rest : List (CompiledCondition Facts)) :
    CompiledCondition Facts :=
  let disjunction := group == .any
  let evaluate := fun facts =>
    rest.foldl (fun status operand =>
      if disjunction then status.or (operand.evaluate facts) else status.and (operand.evaluate facts))
      (first.evaluate facts)
  ⟨if group == .unlessAll then fun facts => (evaluate facts).not else evaluate,
    first.inputs ++ rest.flatMap (·.inputs)⟩

/-- Unmarked syntax with one condition simply passes it through. Unmarked syntax
with multiple conditions is ambiguous, never silently interpreted as an AND. The
caller resolves source anchors into typed fact queries, not token strings. -/
def ClauseTree.compileCondition (tree : ClauseTree Component)
    (fact : Lean.Name → Option (Facts → FactStatus)) :
    Except ConditionError (CompiledCondition Facts) := do
  let compiled := tree.fold fun label children => do
    let parts : List (CompiledCondition Facts) := (← children.mapM id).filterMap id
    let note := label.cat.note
    let group := note.bind (·.conditionGrouping)
    if let some name := note.bind (·.conditionInput) then
      unless label.terminal?.isSome && parts.isEmpty && group.isNone do throw .nonLeafOperand
      let some resolve := fact name | throw (.unresolvedInput name)
      return some ⟨resolve, [name]⟩
    match group, parts with
    | some _, [] => throw .missingOperand
    | some grouping, first :: rest => return some (combineCondition grouping first rest)
    | none, [] => return none
    | none, [only] => return some only
    | none, _ => throw .ungroupedOperands
  match ← compiled with
  | none => throw .missingRoot
  | some condition =>
      unless condition.inputs.eraseDups.length == condition.inputs.length do throw .duplicateInput
      return condition

end CnLaw.Syntax
