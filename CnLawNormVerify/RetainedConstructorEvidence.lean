import CnLaw.Kernel.Syntax.Article
import CnLawNormVerify.Comparison
import CnLaw.Kernel.Syntax.Model.ScopedMembers
import Lean.Meta.Eval

open Lean CnLaw CnLaw.LawSource CnLaw.LegalModel CnLaw.Syntax

namespace CnLawNormVerify

/-- Accept the formal tree's compact print only when it reconstructs the
independently pinned complete structural unit. -/
private def retainsPrint (source : SourceText) (tree : Tree)
    (structures : List NormSemanticsPilot.SourceStructure)
    (sources : List NormSemanticsPilot.CompleteSourceEvidence) : Bool :=
  match NormSemanticsPilot.verifiedCompleteSource? source structures sources with
  | none => false
  | some full =>
    !source.quotation.isEmpty && String.join tree.tokens == source.quotation &&
      (full.quotation == source.quotation || full.quotation.replace "\n" "" == source.quotation)

def retainsFullPrint (sentence : SentenceProjection)
    (structures : List NormSemanticsPilot.SourceStructure)
    (sources : List NormSemanticsPilot.CompleteSourceEvidence) : Bool :=
  retainsPrint sentence.source sentence.tree structures sources

private structure RetainedBinding (α : Type) where
  reader : Name
  identity : α
  anchor : Anchor
  selection : Bool

/-- Read only generated payloads with a direct reader of that payload from the
supplied tree. Constructor names found elsewhere in a model do not qualify. -/
private unsafe def retainedBinding? (payload : Name)
    (resolve : Name → MetaM (Option α)) : MetaM (Option (RetainedBinding α)) := do
  let env ← getEnv
  let some identity ← resolve payload | return none
  let some accessor := env.find? (payload.appendAfter "AtNode") | return none
  let some (.lam _ _ body _) := accessor.value? | return none
  let arguments := body.getAppArgs
  let selection := body.isAppOf ``ClauseTree.localValueAt
  unless (selection || body.isAppOf ``ClauseTree.boundValueAt) && arguments.size >= 3 &&
    arguments[arguments.size - 3]! == mkBVar 0 && arguments.back!.isConstOf payload do return none
  let anchor ← Meta.evalExpr Anchor (mkConst ``Anchor) arguments[arguments.size - 2]!
  return some ⟨payload.getPrefix, identity, anchor, selection⟩

private def hasCheckedTerminal (tree : Tree) (binding : RetainedBinding α) : Bool := Id.run do
  let [actual] := tree.anchors.filter (·.slot == binding.anchor.slot) | return false
  unless (tree.uniqueSlotSpan? actual.slot).isSome do return false
  let mut expected := binding.anchor
  if binding.selection then
    let [parent] := tree.subtrees.filter (fun p =>
        p.children.any (·.value.cat.slot == some actual.slot)) | return false
    expected := expected.inSelection (parent.children.any (·.value.cat.dependency == some .conj))
  return actual == expected

/-- Collect constructor coverage from verified formal trees. A literal word,
unused typed value, mismatched reading, or ambiguous anchor cannot grant it. -/
private unsafe def checkedBindings [BEq α] [Hashable α] (resolve : Name → MetaM (Option α))
    (structures : List NormSemanticsPilot.SourceStructure)
    (sources : List NormSemanticsPilot.CompleteSourceEvidence) : MetaM (Std.HashSet α) := do
  let env ← getEnv
  let mut result : Std.HashSet α := {}
  for i in [:env.header.moduleNames.size] do
    Core.checkSystem "checkedRetainedConstructors"
    let projections := articleProjectionTag.ext.getModuleEntries env i
    if projections.isEmpty then continue
    let mut bindings : NameMap (Array (RetainedBinding α)) := {}
    for payload in formalizedNodePayloadTag.ext.getModuleEntries env i do
      if let some evidence ← retainedBinding? payload resolve then
        bindings := bindings.insert evidence.reader ((bindings.get? evidence.reader).getD #[] |>.push evidence)
    if bindings.isEmpty then continue
    for decl in projections do
      let article ← Meta.evalExpr ArticleProjection (mkConst ``ArticleProjection)
        (← projectionValueExpr decl)
      for sentence in article.sentences do
        let reader := decl.getPrefix.getPrefix ++ sentence.legacyDeclarationKey
        let some candidates := bindings.get? reader | continue
        unless retainsFullPrint sentence structures sources do continue
        for candidate in candidates do
          if hasCheckedTerminal sentence.tree candidate then
            result := result.insert candidate.identity
  return result

unsafe def checkedRetainedConstructors (typeModules : Std.HashSet String)
    (structures : List NormSemanticsPilot.SourceStructure)
    (sources : List NormSemanticsPilot.CompleteSourceEvidence) : MetaM (Std.HashSet Name) :=
  checkedBindings (fun payload => do
    let env ← getEnv
    let type ← Meta.whnf (← getConstInfo payload).type
    let some typeName := type.constName? | return none
    let some typeModule := env.getModuleIdxFor? typeName | return none
    unless typeModules.contains env.header.moduleNames[typeModule]!.toString &&
        (actionTypeTag.hasTag env typeName || nonActionTypeTag.hasTag env typeName) do return none
    let some constructor := (← Meta.whnf (mkConst payload)).getAppFn.constName? | return none
    let some (.ctorInfo constructorInfo) := env.find? constructor | return none
    unless constructorInfo.induct == typeName do return none
    return some constructor) structures sources

/-- A verified numbered source must reconstruct the independently pinned
complete printing. The native resolver checks the actual predicate, argument,
condition and object occurrences against the selected source. Coverage is
returned as the existing governed clauses rather than reintroducing artificial
role keys or recovering such keys from declaration names. -/
def checkedNumberedItems? (query : SourceQuery Component (NumberedSource SourcePayloadBinding))
    (structures : List NormSemanticsPilot.SourceStructure)
    (sources : List NormSemanticsPilot.CompleteSourceEvidence) :
    Option (List (String × GovernedItem CnLaw.Objects.ObjectId SourcePayloadBinding CnLaw.Objects.ObjectId)) := do
  let tree ← query.tree.layout.tree? (query.tree.components.map (·.text))
  guard (retainsPrint query.reading.source tree structures sources)
  query.tree.numberedGovernedItems? query.value

end CnLawNormVerify
