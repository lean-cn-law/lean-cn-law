import CnLaw.Kernel.Syntax.Query.SourceQueries.Predicates

/-! Runtime assessment of the actual native predicate members and their
independent factual observations. Authoring imports the geometry, not
these case adapters. -/
namespace CnLaw.Syntax
open CnLaw.Organization
open Objects (ObjectId)

/-- Direct coordination of predications uses the same member observation
as a normative position, while the separately interpreted modality and
rule applicability are not inferred from a grammatical role. -/
structure PredicateMemberCase where
  party : ObjectId
  selector : NormativeMemberSelector
  observe : SourcePredicateFrame → SourceBinding (Option ObjectId) → FactStatus
  /-- None selects the party's actual actions. Some assesses every source
  member under the supplied applicability scope, retaining negated rows. -/
  scope : Option FactStatus := none

private def PredicateMemberCase.assess (facts : PredicateMemberCase)
    (frames : List SourcePredicateFrame) :
    Except ConditionError (List (SourcePredicateFrame × List NormativeMemberReport)) := do
  let mut reports := []
  for frame in frames do
    let some holder := frame.subjectBinding?.bind (·.value) | throw .invalidScope
    if holder == facts.party || facts.scope.isSome then
      let status := Observation.partyScope (facts.scope.getD .established) holder facts.party
      let some members := frame.memberReports? facts.selector
        (fun member => status.and (facts.observe frame member)) | throw .invalidScope
      reports := reports ++ [(frame, members)]
  return reports

instance : SourceQueryEvaluation (List SourcePredicateFrame) PredicateMemberCase
    (Except ConditionError (List (SourcePredicateFrame × List NormativeMemberReport))) where
  localOccurrence := true
  evaluate query facts := do
    facts.assess (← query.validatedPredicateFrames)

instance : SourceQueryEvaluation SourcePredicateFrame PredicateMemberCase
    (Except ConditionError (List (SourcePredicateFrame × List NormativeMemberReport))) where
  localOccurrence := true
  evaluate query facts := do
    facts.assess [← query.validatedPredicateFrame]

/-- A case that asks about actual participants and observed performance,
rather than treating the presence of a subject as proof of an individual
legal duty. Applicability belongs to the selected target; performance
observations remain separate for every actual subject occurrence. -/
structure PredicateParticipationCase where
  selector : NormativeMemberSelector
  applicable : SourcePredicateFrame → SourceBinding (Option ObjectId) → FactStatus
  performed : SourcePredicateFrame → SourceBinding (Option ObjectId) →
    SourceBinding (Option ObjectId) → FactStatus

/-- Observe each actual subject occurrence without turning a grammatical
participant into a separate duty. Both nominal members and their predicative
qualifications use this participant reader. -/
private def participantReports (subjects : List (SourceBinding (Option ObjectId)))
    (observe : SourceBinding (Option ObjectId) → FactStatus) : List NormativeMemberReport :=
  subjects.map fun subject => ⟨subject, observe subject⟩

structure PredicateParticipationReport where
  member : SourceBinding (Option ObjectId)
  applicability : FactStatus
  participants : List NormativeMemberReport
  deriving BEq

private def PredicateParticipationCase.assess (facts : PredicateParticipationCase)
    (frames : List SourcePredicateFrame) :
    Except ConditionError (List (SourcePredicateFrame × List PredicateParticipationReport)) :=
  frames.mapM fun frame => do
    let some subjects := frame.subjectBindings? | throw .invalidScope
    let some members := frame.observeMembers? facts.selector (fun member =>
      ({ member, applicability := facts.applicable frame member,
         participants := participantReports subjects (fun subject => facts.performed frame subject member) } :
         PredicateParticipationReport)) | throw .invalidScope
    return (frame, members)

instance : SourceQueryEvaluation (List SourcePredicateFrame) PredicateParticipationCase
    (Except ConditionError (List (SourcePredicateFrame × List PredicateParticipationReport))) where
  localOccurrence := true
  evaluate query facts := do
    facts.assess (← query.validatedPredicateFrames)

instance : SourceQueryEvaluation SourcePredicateFrame PredicateParticipationCase
    (Except ConditionError (List (SourcePredicateFrame × List PredicateParticipationReport))) where
  localOccurrence := true
  evaluate query facts := do
    facts.assess [← query.validatedPredicateFrame]

/-- A conditional rule's applicability is selected by its actual condition
plan. Participation evidence remains independent of that result; the case
provider cannot substitute its own rule applicability. -/
structure RuleParticipationCase (Facts : Type) where
  scope : FactStatus
  evidence : Facts
  selector : NormativeMemberSelector
  performed : SourcePredicateFrame → SourceBinding (Option ObjectId) →
    SourceBinding (Option ObjectId) → FactStatus

/-- Single-target conditional participation uses the same actual source
predicate and participant assessment as the ordinary frame query. The
whole rule's applicability may not be attributed to several independent
targets; that requires a separately scoped member rule. -/
instance [ConditionEvidence.{u} Facts Input] : SourceQueryEvaluation.{u}
    (RulePair.Rule (FactStatus × Input) Effect FactStatus) (RuleParticipationCase Facts)
    (Except ConditionError (ConditionalConclusion Effect ×
      List (SourcePredicateFrame × List PredicateParticipationReport))) where
  localOccurrence := true
  evaluate query facts := do
    let key := sourceNode query.name
    unless query.hasSelectedProvision && query.tree.matchesReading query.reading do throw .invalidScope
    let some (path, part) := query.tree.fieldOccurrence? key | throw .missingRoot
    let some binding := sourceBindingOfNamed path key part.value | throw .invalidScope
    unless binding.value.isNone && binding.referent.isNone && binding.meaning.isNone do throw .invalidScope
    let answer ← query.tree.queryRule query.model query.field facts.scope facts.evidence (agreement := none)
    let some frame := query.tree.predicateFrameFor? key | throw .invalidScope
    let some [_] := frame.membersFor? facts.selector | throw .invalidScope
    let assessment : PredicateParticipationCase :=
      ⟨facts.selector, fun _ _ => answer.status, facts.performed⟩
    return (answer, ← assessment.assess [frame])

/-- A predicative qualification supplies a separately observable source
occurrence. The caller supplies the factual interpretation of its link to the
governing action, not an author-programmed list of purposes or predicates. -/
structure PredicateQualificationCase where
  applicable : SourcePredicateFrame → SourceNominalPredication → FactStatus
  performed : SourcePredicateFrame → SourceBinding (Option ObjectId) →
    SourceNominalPredication → FactStatus

structure PredicateQualificationReport where
  qualification : SourceNominalPredication
  applicability : FactStatus
  participants : List NormativeMemberReport
  deriving BEq

private def PredicateQualificationCase.assess (facts : PredicateQualificationCase)
    (tree : ClauseTree Component) (frames : List SourcePredicateFrame) :
    Except ConditionError (List (SourcePredicateFrame × List PredicateQualificationReport)) := do
  frames.mapM fun frame => do
    let some subjects := frame.subjectBindings? | throw .invalidScope
    let some qualifications := tree.qualifyingPredications? frame [] | throw .invalidScope
    return (frame, qualifications.map fun qualification =>
      { qualification, applicability := facts.applicable frame qualification,
        participants := participantReports subjects (fun subject => facts.performed frame subject qualification) })

instance : SourceQueryEvaluation SourcePredicateFrame PredicateQualificationCase
    (Except ConditionError (List (SourcePredicateFrame × List PredicateQualificationReport))) where
  localOccurrence := true
  evaluate query facts := do
    facts.assess query.tree [← query.validatedPredicateFrame]

instance : SourceQueryEvaluation (List SourcePredicateFrame) PredicateQualificationCase
    (Except ConditionError (List (SourcePredicateFrame × List PredicateQualificationReport))) where
  localOccurrence := true
  evaluate query facts := do
    facts.assess query.tree (← query.validatedPredicateFrames)


/-- Factual evidence for a governed clausal content. The actual subject,
content and explicitly marked dependent predicates come from the selected
source. `qualify` interprets the participants of that actual content; their
coordination alone does not impose a universal or existential legal test. -/
structure ConditionalClausalCase where
  scope : FactStatus
  governing : SourcePredicateFrame → FactStatus
  qualify : SourcePredicateFrame → FactStatus
  condition : SourcePredicateFrame → List SourcePredicateFrame → FactStatus
  observed : SourcePredicateFrame → FactStatus

structure ConditionalClausalReport where
  content : SourcePredicateFrame
  applicability : FactStatus
  observation : FactStatus
  deriving BEq

/-- Resolve an explicitly marked condition only at a genuine dependent
of this grammatical content. A group marker retains all its actual members;
a lexical condition selects one matching head, never a neighboring clause. -/
private def ClauseTree.clausalConditionFrames? (tree : ClauseTree Component)
    (content : SourcePredicateFrame) (part : ClauseTree Component) (key : Lean.Name) :
    Option (List SourcePredicateFrame) := do
  let some (localPath, _) := part.fieldOccurrence? key | none
  let path := content.source * localPath
  let [argument] := content.arguments.filter (fun arg =>
    arg.source.depth ≤ path.depth && path.take arg.source.depth == arg.source &&
    ![.nsubj, .csubj, .obj, .iobj].contains arg.role) | none
  let frames ← tree.predicateExtentFrames? argument.source false
  if path == argument.source then return frames
  let [frame] := frames.filter (fun frame => frame.source == path || frame.headSource == path) | none
  return [frame]

private def ConditionalClausalCase.assess (facts : ConditionalClausalCase)
    (tree : ClauseTree Component) (governor : SourcePredicateFrame) :
    Except ConditionError (List ConditionalClausalReport) := do
  let clauses := governor.arguments.filter (fun arg => [.ccomp, .xcomp].contains arg.role)
  if clauses.isEmpty then throw .invalidScope
  let general := facts.scope.and (facts.governing governor)
  let reports ← clauses.mapM fun clause => do
    let some contents := tree.predicateExtentFrames? clause.source false | throw .invalidScope
    contents.mapM fun content => do
      let some (part : ClauseTree Component) := tree.subtreeAt content.source | throw .invalidScope
      let plan ← ClauseTree.compileCondition (Facts := Unit) part fun key => do
        let conditions ← tree.clausalConditionFrames? content part key
        return fun _ => facts.condition content conditions
      return ({ content, applicability := (general.and (facts.qualify content)).and (plan.evaluate ()), observation := facts.observed content } : ConditionalClausalReport)
  return reports.flatten

instance : SourceQueryEvaluation SourcePredicateFrame ConditionalClausalCase
    (Except ConditionError (List ConditionalClausalReport)) where
  localOccurrence := true
  evaluate query facts := do
    facts.assess query.tree (← query.validatedPredicateFrame)

end CnLaw.Syntax
