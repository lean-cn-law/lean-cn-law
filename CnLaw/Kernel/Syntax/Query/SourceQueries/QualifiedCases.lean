import CnLaw.Kernel.Syntax.Query.SourceQueries.Predicates

/-! Source-scoped case evaluation of qualified nominal members. -/
namespace CnLaw.Syntax

open CnLaw.Organization
open Objects (ObjectId)

/-- Select one of the actual stated members of a temporal predicate.
This is a case about a source member, not a claim that all unlisted
legal circumstances are necessarily excluded. -/
structure TemporalNominalMemberEvidence where
  selector : NormativeMemberSelector
  selected : ObjectId
  observe : SourceTemporalNominalPremise → SourcePredicateFrame → SourceBinding (Option ObjectId) → FactStatus

def TemporalNominalMemberEvidence.status (facts : TemporalNominalMemberEvidence)
    (premise : SourceTemporalNominalPremise) : FactStatus := Id.run do
  let [content] := premise.contents | return .undetermined
  let some members := content.membersFor? facts.selector | return .undetermined
  let found := members.filter (fun member => member.value == some facts.selected)
  match found with
  | [actual] => return facts.observe premise content actual
  | [] => return if members.all (·.value.isSome) then .negated else .undetermined
  | _ => return .undetermined

/-- Each qualifier occurrence supplies its own case endpoint, additional
qualifications and observation. The actual grammatical member, qualifier,
and any referential constraint are all resolved from the selected source. -/
structure ScopedQualifiedMemberCase where
  scope : FactStatus
  holder : QualifiedNominalEvidence
  temporal : Option TemporalNominalMemberEvidence := none
  memberRole : UD.DepRel
  qualifierRole : UD.DepRel
  referent : SourceNominalQualification → Option ObjectId
  identity : SourcePredicateFrame → SourceNominalQualification → ObjectId → FactStatus
  qualification : SourceNominalQualification → SourceNominalQualification → ObjectId → FactStatus
  reference : SourceArgumentBinding → Option ObjectId
  observe : SourceBinding CnLaw.NKind → SourcePredicateFrame → SourceNominalQualification → ObjectId → FactStatus

structure ScopedQualifiedMemberReport where
  modality : SourceBinding CnLaw.NKind
  predicate : SourcePredicateFrame
  edge : SourceNominalQualification
  referent : Option ObjectId
  applicability : FactStatus
  observation : FactStatus
  deriving BEq

def ScopedQualifiedMemberReport.status (report : ScopedQualifiedMemberReport) : FactStatus :=
  report.applicability.and report.observation

/-- Resolve the distinctness constraint only against the actual unique
argument named by the interpretation. Other members do not lend a referent
to this edge, even when their legal category is identical. -/
private def ScopedQualifiedMemberCase.constraintStatus (facts : ScopedQualifiedMemberCase)
    (governor : SourcePredicateFrame) (referent : ObjectId) (constraint : ReferentConstraint) : FactStatus :=
  match constraint with
  | .distinctFromDependency role =>
    match governor.argumentAt? role with
    | none => .undetermined
    | some argument =>
      match argument.bindings with
      | [_] =>
        let reference := if role == .nsubj then some facts.holder.participant else facts.reference argument
        match reference with
        | some actual => FactStatus.ofBool (referent != actual)
        | none => .undetermined
      | _ => .undetermined

private def ScopedQualifiedMemberCase.report (facts : ScopedQualifiedMemberCase)
    (governor : SourcePredicateFrame) (modality : SourceBinding CnLaw.NKind)
    (content : SourcePredicateFrame) (nominal : SourceNominalFrame)
    (edge : SourceNominalQualification) (due : FactStatus) :
    Except ConditionError ScopedQualifiedMemberReport := do
  unless nominal.predications.isEmpty do throw .invalidScope
  for q in nominal.qualifications do
    unless q.governed == nominal.headBinding || nominal.directQualifications.any (fun e =>
      e.role == facts.qualifierRole && e.modifier == q.governed) do
      throw .invalidScope
  let owner := facts.referent edge
  let some actual := owner | return ⟨modality,content,edge,none,due.and .undetermined,.undetermined⟩
  let qualifications := nominal.qualifications.filter fun q =>
    (q.governed == nominal.headBinding && q.role != facts.qualifierRole) || q.governed == edge.modifier
  let mut qualification := FactStatus.all (qualifications.map (fun q => facts.qualification edge q actual))
  qualification := qualification.and (facts.identity governor edge actual)
  for meaning in nominal.meanings do
    if meaning.governed == edge.modifier then
      unless meaning.role == .det || meaning.role == .amod do throw .invalidScope
      let some (.referentConstraint constraint) := meaning.modifier.meaning | throw .invalidScope
      qualification := qualification.and (facts.constraintStatus governor actual constraint)
    else if meaning.governed == nominal.headBinding then
      -- This contract has no actual case endpoint for a constraint on the
      -- target itself; do not silently drop a typed qualification.
      throw .invalidScope
    else
      unless (nominal.directQualifications.any (fun q =>
        q.role == facts.qualifierRole && q.modifier == meaning.governed)) do
        throw .invalidScope
  return ⟨modality,content,edge,owner,due.and qualification,facts.observe modality content edge actual⟩

private def ScopedQualifiedMemberCase.assess (facts : ScopedQualifiedMemberCase)
    (tree : ClauseTree Component) (actual : SourcePredicateFrame) :
    Except ConditionError (FactStatus × List ScopedQualifiedMemberReport) := do
  let some (holder, facets) := tree.unconditionedNativeHolder? actual | throw .invalidScope
  let some normative := tree.normativeFrameFrom? actual | throw .invalidScope
  let temporal ← match normative.temporalPremises, facts.temporal with
    | [], none => pure FactStatus.established
    | [premise], some evidence => pure (evidence.status premise)
    | _, _ => throw .invalidScope
  let due := (facts.scope.and (facts.holder.observeQualified holder facets)).and temporal
  let mut reports := []
  for position in normative.positions do
    for content in position.contents do
      let some argument := content.argumentAt? facts.memberRole | throw .invalidScope
      let .nominal members := argument.value | throw .invalidScope
      let frames := argument.nominalFrames
      unless !frames.isEmpty && frames.length == members.length do throw .invalidScope
      for nominal in frames do
        let edges := nominal.directQualifications.filter (·.role == facts.qualifierRole)
        if edges.isEmpty then throw .invalidScope
        for edge in edges do
          reports := reports ++ [← facts.report actual position.modality content nominal edge due]
  return (due, reports)

instance : SourceQueryEvaluation SourcePredicateFrame ScopedQualifiedMemberCase
    (Except ConditionError (FactStatus × List ScopedQualifiedMemberReport)) where
  localOccurrence := true
  evaluate query facts := do
    facts.assess query.tree (← query.validatedPredicateFrame)

end CnLaw.Syntax
