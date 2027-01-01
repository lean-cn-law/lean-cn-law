import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases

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
  temporal : Option (SourceTemporalNominalPremise → Option TemporalNominalMemberEvidence) := none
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

/-- Resolve the existing scalar relation only against the actual unique
argument. The general source-group reader below is required for plural
or explicitly named antecedents; there is no implicit scalar projection. -/
private def ScopedQualifiedMemberCase.constraintStatus (facts : ScopedQualifiedMemberCase)
    (governor : SourcePredicateFrame) (referent : ObjectId) (constraint : ReferentConstraint) : FactStatus :=
  let observed (role : UD.DepRel) : Option ObjectId := do
    let argument ← governor.argumentAt? role
    let [_] := argument.bindings | none
    if role == .nsubj then some facts.holder.participant else facts.reference argument
  match constraint with
  | .distinctFromDependency role =>
    (observed role).map (fun actual => FactStatus.ofBool (referent != actual)) |>.getD .undetermined
  | .sameFromDependency role =>
    (observed role).map (fun actual => FactStatus.ofBool (referent == actual)) |>.getD .undetermined
  | .sameFromSource _ | .complementFromSource _ | .currentInstrument | .precedingSentence | .discoursePerspective => .undetermined

/-- The actual positive referential relation contains an ordered source
group, not a synthetic group identity or proof of the case observations.
The entire selected provision/quotation and each individual binding remain
available, including same-identity occurrences at different paths. -/
structure SourceReferentGroup where
  origin : CnLaw.LawSource.SourceText
  reference : SourceBinding ReferentConstraint
  antecedent : GornAddress
  members : List (SourceBinding (Option ObjectId))
  nominal : List SourceNominalMember

structure SourceReferentObservation where
  member : SourceBinding (Option ObjectId)
  status : FactStatus
  deriving BEq

/-- Observe each actual member independently. No implicit conjunction,
disjunction, equality of persons, or numerical cardinality is supplied. -/
def SourceReferentGroup.observe (group : SourceReferentGroup)
    (evidence : SourceBinding (Option ObjectId) → FactStatus) :
    List SourceReferentObservation :=
  group.members.map fun member => ⟨member, evidence member⟩

private def withinSource (outer inner : GornAddress) : Bool :=
  inner.depth ≥ outer.depth && inner.take outer.depth == outer

/-- An explicit antecedent may govern its own clause or an actual dependent
clause nested within it. Unrelated sister clauses are not implicit scopes;
their separate discourse/control interpretation must be independently added. -/
private def ClauseTree.referentScope? (tree : ClauseTree Component)
    (antecedent reference : GornAddress) : Bool := Id.run do
  let some owner := tree.enclosingClauseAt? antecedent | return false
  let some host := tree.enclosingClauseAt? reference | return false
  unless withinSource owner host do return false
  -- Each new finite clause boundary below the antecedent's governing
  -- clause must be an actual dependent clause, not a coordinated sister.
  return (List.range (host.depth - owner.depth)).all fun offset => Id.run do
    let path := host.take (owner.depth + offset + 1)
    let some (node : ClauseTree Component) := tree.subtreeAt path | return false
    if node.value.cat.linguistic != some .S then return true
    return [some .acl, some .advcl, some .ccomp, some .xcomp, some .csubj].contains node.value.cat.dependency

/-- Project the actual nominal members once; a missing/unknown head or
another referential marker must not be recursively guessed as an antecedent.
This is the same located nominal geometry used by all native arguments. -/
private def checkedReferentMembers? (ancestor : GornAddress)
    (geometry : List SourceNominalMember) : Option (List (SourceBinding (Option ObjectId))) := do
  guard (!geometry.isEmpty && geometry.all (fun member => member.resolution != .unresolved))
  let members ← geometry.mapM (·.headBinding)
  guard ((members.map (·.source)).eraseDups.length == members.length)
  guard (members.all fun member =>
    withinSource ancestor member.source &&
      (match member.reference? with | some (.object _) | some (.category _ _) => true | _ => false) &&
      (match member.meaning with | some (.referentConstraint _) => false | _ => true))
  return members

/-- Resolve a positive reference from an actual selected sentence only.
The marker belongs to one overt pronoun. Role resolution uses the actual
predicate arguments, while explicitly interpreted references use the same
unique source endpoint index as other attachment consumers. Both report
the same checked nominal member source group. -/
def SourceQuery.referentGroupFor? (source : NativeSentenceSource)
    (key : Lean.Name) : Option SourceReferentGroup := do
  let some source := source.validatedOrigins? | none
  guard (source.tree.matchesReading source.reading)
  let some (path, pronoun) := source.tree.fieldOccurrence? key | none
  guard (pronoun.children.isEmpty && pronoun.value.cat.linguistic == some (.lex .PRON))
  let binding ← sourceBindingOf path pronoun.value
  guard (binding.declaration == key && binding.reference?.isNone)
  let marker ← binding.projectMeaning? fun meaning => match meaning with
    | .referentConstraint constraint => some constraint
    | _ => none
  let occurrences := sourceOccurrences source.tree
  let [(_, span, _)] := occurrences.filter (fun (p, _, _) => p == path) | none
  let selection : Option (GornAddress × List SourceNominalMember) := match marker.value with
    | .distinctFromDependency _ | .complementFromSource _ | .currentInstrument | .precedingSentence | .discoursePerspective => none
    | .sameFromSource ref => do
      let (target, preceding) ← resolveSourceEndpoint? occurrences ref
      guard (preceding.2 ≤ span.1 && source.tree.referentScope? target path)
      let some node := source.tree.subtreeAt target | none
      guard (node.value.cat.isNominalConstituent)
      let actual ← source.tree.locatedNominalMembers? target
      return (target, actual)
    | .sameFromDependency role => do
      let clause ← source.tree.enclosingClauseAt? path
      let frames ← source.tree.predicateExtentFrames? clause false
      let referring := frames.filter (fun frame => frame.arguments.any (fun argument =>
        withinSource argument.source path))
      guard (!referring.isEmpty)
      let arguments : List SourceArgumentBinding ← referring.mapM (·.argumentAt? role)
      let [argument] := arguments.eraseDups | none
      let target := argument.source
      let [(_, preceding, _)] := occurrences.filter (fun (p, _, _) => p == target) | none
      guard (preceding.2 ≤ span.1 && source.tree.enclosingClauseAt? target == some clause)
      return (target, argument.nominalStructure)
  let (antecedent, geometry) ← selection
  let members ← checkedReferentMembers? antecedent geometry
  return ⟨source.reading.source, marker, antecedent, members, geometry⟩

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

/-- One report projection for both an independently scoped predicate
and a source-derived rule whose actual conditions have already been
validated. Actual modality and attachment geometry are identical. -/
private def ScopedQualifiedMemberCase.reports (facts : ScopedQualifiedMemberCase)
    (normative : SourceNormativeFrame) (due : FactStatus) :
    Except ConditionError (FactStatus × List ScopedQualifiedMemberReport) := do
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
          reports := reports ++ [← facts.report normative.governing position.modality content nominal edge due]
  return (due, reports)

private def ScopedQualifiedMemberCase.assess (facts : ScopedQualifiedMemberCase)
    (tree : ClauseTree Component) (actual : SourcePredicateFrame) :
    Except ConditionError (FactStatus × List ScopedQualifiedMemberReport) := do
  let some (holder, facets) := tree.unconditionedNativeHolder? actual | throw .invalidScope
  let some normative := tree.normativeFrameFrom? actual | throw .invalidScope
  let temporal ← match normative.temporalPremises, facts.temporal with
    | [], none => pure FactStatus.established
    | [], some _ => throw .invalidScope
    | _ :: _, none => throw .invalidScope
    | premises, some evidence =>
      pure (FactStatus.all (premises.map fun premise =>
        (evidence premise).map (·.status premise) |>.getD .undetermined))
  let due := (facts.scope.and (facts.holder.observeQualified holder facets)).and temporal
  facts.reports normative due

instance : SourceQueryEvaluation SourcePredicateFrame ScopedQualifiedMemberCase
    (Except ConditionError (FactStatus × List ScopedQualifiedMemberReport)) where
  localOccurrence := true
  evaluate query facts := do
    facts.assess query.tree (← query.validatedPredicateFrame)

/-- Read each actual coordinated normative predicate through the same
qualified-member evaluator; every branch keeps its own scope and evidence. -/
instance : SourceQueryEvaluation (List SourcePredicateFrame) ScopedQualifiedMemberCase
    (Except ConditionError (List (FactStatus × List ScopedQualifiedMemberReport))) where
  localOccurrence := true
  evaluate query facts := do
    let frames ← query.validatedPredicateFrames
    frames.mapM (facts.assess query.tree)

/-- A condition-bearing generated rule uses the existing condition
compiler to establish the common due status. Qualified members then use
exactly the same report projection as a native unconditioned predicate. -/
instance [ConditionEvidence.{u} QualifiedNominalEvidence Input] :
    SourceQueryEvaluation.{u}
      (RulePair.Rule (FactStatus × Input) SourceNormativeFrame FactStatus) ScopedQualifiedMemberCase
      (Except ConditionError (FactStatus × List ScopedQualifiedMemberReport)) where
  localOccurrence := true
  evaluate query facts := do
    unless facts.temporal.isNone do throw .invalidScope
    let (due, normative) ← query.validatedNormativeFrame facts.scope facts.holder
    facts.reports normative due

end CnLaw.Syntax
