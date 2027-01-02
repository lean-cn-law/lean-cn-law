import CnLaw.Kernel.Syntax.Query.SourceQueries.Relations

/-! Source queries: cases. -/
namespace CnLaw.Syntax

open CnLaw.Organization
open Objects (ObjectId)

/-- A question about the selected named word or phrase itself, distinct
from evaluation of a legal rule or any facts supplied by a caller. -/
inductive SourceNodeCase where
  | selected

structure SourceNodeConclusion (Value : Type) where
  model : LegalModel Value
  node : Lean.Name
  path : GornAddress
  quotation : String

instance : SourceQueryEvaluation.{u} Value SourceNodeCase
    (Except ConditionError (SourceNodeConclusion Value)) where
  localOccurrence := true
  evaluate query
    | .selected => do
      unless query.tree.matchesReading query.reading do throw .invalidScope
      let name := sourceNode query.name
      let some (path, part) := query.tree.fieldOccurrence? name | throw .missingRoot
      return ⟨query.model, name, path, String.join (part.components.map (·.text))⟩

/-- The sentence's structural query exposes actual grammatical frames;
the caller does not request a legal effect or choose source operands. -/
inductive SourceStructureCase where
  | predicateFrames

instance : SourceQueryEvaluation.{u} (LegalModel Model) SourceStructureCase
    (Except ConditionError (List (PredicateArguments ObjectId ObjectId ObjectId))) where
  localOccurrence := true
  evaluate query
    | .predicateFrames =>
      if query.tree.matchesReading query.reading then query.tree.sharedPredicateArguments else .error .invalidScope

/-- A case about authorization under a particular legal provision.
The evidence providers receive the source action and actual member as well
as the law and provision. The case does not supply any of those source IDs.
The selected syntactic role may denote a patient subject or another overt
core participant; a legal basis is not a substitute for a participant. -/
structure ProvisionActionCase where
  scope : FactStatus
  participant : UD.DepRel
  applicable : ObjectId → ObjectId → FactStatus
  authority : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus

instance : SourceQueryEvaluation SourcePredicateFrame ProvisionActionCase
    (Except ConditionError (CnLaw.NKind × List NormativeMemberReport)) where
  localOccurrence := true
  evaluate query facts := do
    unless query.tree.matchesReading query.reading do throw .invalidScope
    let some frame := query.tree.predicateFrameFor? (sourceNode query.name) | throw .invalidScope
    unless frame == query.value do throw .invalidScope
    let some kind := frame.modality? | throw .invalidScope
    unless [CnLaw.NKind.permission, .power].contains kind &&
        [.nsubj, .obj, .iobj].contains facts.participant do throw .invalidScope
    let some action := frame.predicate | throw .invalidScope
    let some (law, provision) := frame.legalProvision? | throw .invalidScope
    let some reports := frame.memberReports? (.dependency facts.participant) (fun member =>
      match member.value with
      | some target => facts.scope.and
          ((facts.authority law provision action target).and (facts.applicable action target))
      | none => .undetermined) | throw .invalidScope
    return (kind, reports)

/-- An independently interpreted apposition keeps both actual occurrences;
missing interpretation never manufactures an identity or legal condition. -/
structure InterpretedApposition where
  apposition : SourceNominalApposition
  reading : Option CnLaw.Interpretation.AppositionReading
  deriving BEq

inductive AppositionCase where
  | selected

private def ClauseTree.appositionReadingAt? (tree : ClauseTree Component)
    (anchor source : GornAddress) : Option CnLaw.Interpretation.AppositionReading := do
  let confirmed ← tree.confirmedAppositionAt? anchor
  if let some link := confirmed then
    if link.supplement == source then return link.reading
  let some (node : ClauseTree Component) := tree.subtreeAt source | none
  guard (node.value.cat.dependency == some .appos)
  let [marker] := node.children.filterMap ClauseTree.nominalAppositionMarker? | none
  let some (.appositionReading reading) := marker.meaning | none
  return reading

instance : SourceQueryEvaluation SourceNominalFrame AppositionCase
    (Except ConditionError (List InterpretedApposition)) where
  localOccurrence := true
  evaluate query _ := do
    unless query.tree.matchesReading query.reading do throw .invalidScope
    let some [actual] := query.tree.nominalFramesFor? (sourceNode query.name) | throw .invalidScope
    unless actual == query.value do throw .invalidScope
    let some appositions := actual.appositions? | throw .invalidScope
    return appositions.map fun selected => ⟨selected, query.tree.appositionReadingAt? actual.source selected.attachment⟩

structure QualifiedMemberCase where
  scope : FactStatus
  observe : ObjectId → ObjectId → FactStatus

structure PartyQualifiedMemberCase where
  scope : FactStatus
  party : ObjectId
  paired : ObjectId → ObjectId → FactStatus
  observe : ObjectId → ObjectId → FactStatus

instance [ObservedConditionInput Input] :
    SourceQueryEvaluation.{u} (RulePair.Rule (FactStatus × Input) Effect FactStatus)
      QualifiedMemberCase (Except ConditionError (List (Effect × ObjectId × FactStatus))) where
  evaluate query facts := query.tree.queryQualifiedMembers query.model query.field facts.scope facts.observe

instance [ObservedConditionInput Input] :
    SourceQueryEvaluation.{u} (RulePair.Rule (FactStatus × Input) Effect FactStatus)
      PartyQualifiedMemberCase (Except ConditionError (List (Effect × ObjectId × FactStatus))) where
  evaluate query facts := query.tree.queryQualifiedMembersForParty query.model query.field
    facts.scope facts.party facts.paired facts.observe

end CnLaw.Syntax
