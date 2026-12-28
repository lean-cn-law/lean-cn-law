import CnLaw.Kernel.Syntax.Query.SourceQueries.BranchEvents
import CnLaw.Kernel.Syntax.Query.Effects
import CnLaw.Kernel.Normative.EffectVerification
import CnLaw.Kernel.Syntax.Model.ScopedMembers

/-! Source-scoped evidence and performance case adapters, independent
of the core authoring compiler's effect-construction helpers. -/
namespace CnLaw.Syntax
open CnLaw.Organization
open Objects (ObjectId)

/-- A selected actor can only match a real source subject. A source-observed
predication may instead report participation evidence on the actual frame,
including the absence of an overt actor; it does not confer legal authority. -/
inductive NativePredicateActorObservation where
  | selected (party : ObjectId)
  | observed (read : SourcePredicateFrame → FactStatus)

instance : Coe ObjectId NativePredicateActorObservation where
  coe := .selected

/-- Observations of a selected actual predicate's local context, object,
and individual source qualifications. Contextual observations are about
the complete stated occurrence; they do not create legal applicability
conditions merely because a grammatical dependent exists. -/
structure NativePredicateObservationCase where
  party : NativePredicateActorObservation
  scope : FactStatus
  context : SourcePredicateFrame → SourceArgumentBinding → List SourceNominalPredicateGroup → FactStatus
  performed : SourcePredicateFrame → SourceNominalFrame → FactStatus
  qualification : SourcePredicateFrame → SourceNominalFrame → SourceNominalQualification → FactStatus
  /-- A case may select an actual typed oblique instead of a direct object.
  The selected argument is not also counted as an independent context. -/
  selector : SourcePredicateFrame → NormativeMemberSelector := fun _ => .dependency .obj
  /-- Joint observations of the actual related branches. The source reader
  supplies the complete group once; a dated event case can reject ambiguous
  role binding before any evidence is read. -/
  related : Option (List SourcePredicateFrame → SourcePredicateFrame → List SourceRelatedPredicateBranch → List FactStatus) := none

/-- Reuse the existing dated named-role event solver, not a second evidence
schema or a case-specific author model. The observed event key is chosen by
that same case schema and remains fixed across all related branches. -/
def NativePredicateObservationCase.withRelatedEvents (facts : NativePredicateObservationCase)
    (event : PredicateEventCase Instant) (eventRole : ObjectId) : NativePredicateObservationCase :=
  { facts with related := some fun governors governing branches =>
      -- The same unique governing occurrence policy as PredicateEventCase's
      -- ordinary grouped query. Repeated action identities cannot share one
      -- event merely because different governing frames contain them.
      match (governors.filter (fun frame => event.predicate.all (fun action => frame.predicate == some action))).eraseDups with
      | [selected] => if selected == governing then event.observeRelated eventRole governing branches
          else branches.map (fun _ => .undetermined)
      | _ => branches.map (fun _ => .undetermined) }

structure SourcePredicateBranchReport where
  source : SourceRelatedPredicateBranch
  observation : FactStatus
  deriving BEq

structure SourcePredicateTargetReport where
  target : SourceNominalFrame
  observation : FactStatus
  /-- Distinct actual qualifications are independently observable evidence.
  A shared center noun does not collapse their source occurrences. -/
  qualifications : List NormativeMemberReport
  predications : List SourcePredicateBranchReport := []
  deriving BEq

structure SourcePredicateObservationReport where
  frame : SourcePredicateFrame
  applicability : FactStatus
  targets : List SourcePredicateTargetReport
  complements : List SourcePredicateBranchReport := []
  deriving BEq

/-- Context predications use the same actual nominal attachment and grouping
reader used in normative and qualified-nominal cases. Non-conjunctive groups
remain grouped, never flattened into an author's argument list. -/
private def ClauseTree.contextPredications? (tree : ClauseTree Component)
    (argument : SourceArgumentBinding) : Option (List SourceNominalPredicateGroup) := do
  let mut groups := []
  for member in argument.nominalStructure do
    for edge in member.attachments do
      if edge.appositionScope.isSome then continue
      if let some (.predication _) := edge.facet then
        let target ← edge.governed
        let group ← tree.nominalPredicateGroup? target edge.role edge.attachment
        groups := groups ++ [group]
  return groups


/-- A scope reads every actual local non-core argument except explicitly
selected pathway arguments, which have their own observation. -/
private def NativePredicateObservationCase.contextStatus (facts : NativePredicateObservationCase)
    (tree : ClauseTree Component) (frame : SourcePredicateFrame)
    (excluded : List GornAddress := []) : Except ConditionError FactStatus := do
  let contexts := frame.arguments.filter (fun actual =>
    ![UD.DepRel.nsubj,.csubj,.obj,.aux,.cop].contains actual.role &&
      !excluded.contains actual.source)
  let statuses ← contexts.mapM fun actual => do
    let some groups := tree.contextPredications? actual | throw .invalidScope
    return facts.context frame actual groups
  return facts.scope.and (FactStatus.all statuses)

/-- One source-based observation reader is shared by ordinary predications
and the controlled instrumental pathway contract. The caller cannot
select a different target, context or actor to fill a source slot. -/
private def NativePredicateObservationCase.assess (facts : NativePredicateObservationCase)
    (tree : ClauseTree Component) (frame : SourcePredicateFrame)
    (governors : List SourcePredicateFrame := []) :
    Except ConditionError (Option SourcePredicateObservationReport) := do
  let actorStatus ← match facts.party with
    | .selected party => do
      let some actualSubjects := frame.subjectBindings? | throw .invalidScope
      let matched := actualSubjects.filter (·.value == some party)
      if matched.isEmpty then pure none else
        if matched.length == 1 then pure (some FactStatus.established) else throw .invalidScope
    | .observed observe => pure (some (observe frame))
  let some actorStatus := actorStatus | return none
  let some members := frame.argumentFor? (facts.selector frame) | throw .invalidScope
  let applicability := actorStatus.and (← facts.contextStatus tree frame [members.source])
  let observeBranches (branches : List SourceRelatedPredicateBranch) :
      Except ConditionError (List SourcePredicateBranchReport) := do
    let some observe := facts.related | throw .invalidScope
    let observations := observe (if governors.isEmpty then [frame] else governors) frame branches
    unless observations.length == branches.length do throw .invalidScope
    return (branches.zip observations).map fun (source, status) =>
      ⟨source, applicability.and status⟩
  if [UD.DepRel.ccomp,.xcomp,.csubj].contains members.role then
    let some branches := tree.argumentPredicateFrames? members | throw .invalidScope
    let some node := tree.subtreeAt members.source | throw .invalidScope
    let complements ← observeBranches (branches.map fun branch =>
      ⟨members.source, members.role, none, node.value.cat.conditionGrouping, branch⟩)
    return some { frame, applicability, targets := [], complements }
  let targets := members.nominalFrames
  unless !targets.isEmpty && targets.map (·.headBinding.optionalObject) == members.bindings do
    throw .invalidScope
  let predications ← if facts.related.isNone then pure [] else do
    let related ← targets.mapM fun target => do
      let groups ← target.predications.mapM fun edge => do
        let some group := tree.nominalPredicateGroup? edge.governed.optionalObject edge.role edge.attachment |
          throw .invalidScope
        return group.predicates.map fun branch =>
          (⟨group.attachment, group.role, some target, some group.grouping, branch⟩ : SourceRelatedPredicateBranch)
      return groups.flatten
    observeBranches related.flatten
  let targets := targets.map fun target =>
    ({ target
       observation := applicability.and (facts.performed frame target)
       qualifications := target.qualifications.map (fun edge =>
         ⟨edge.modifier.optionalObject, applicability.and (facts.qualification frame target edge)⟩)
       predications := predications.filter (fun report => report.source.target == some target) }
       : SourcePredicateTargetReport)
  return some {frame, applicability, targets}

/-- Ask about the actual predications of one selected legal sentence,
retaining independent local contexts even when actions share a subject. -/
def SourceQuery.predicateObservations (source : NativeSentenceSource)
    (facts : NativePredicateObservationCase) (choice : Option Lean.Name := none) :
    Except ConditionError (List SourcePredicateObservationReport) := do
  let some frames := source.predicateFramesForChoice? choice | throw .invalidScope
  return (← frames.mapM (fun frame => facts.assess source.tree frame frames)).filterMap id

/-- A case asks what has been observed about each actual instrumental
pathway. The governing target and local contexts are factual inputs about
the realized source. The same legal actor is required by this controlled
pathway contract. -/
structure InstrumentalPathwaysCase extends NativePredicateObservationCase where
  governing : SourcePredicateFrame → SourceNominalFrame → FactStatus

structure InstrumentalPathwayReport extends SourcePredicateObservationReport where
  marker : SourceBinding ArgumentStructure.ThetaRole
  governing : SourcePredicateFrame
  governingTarget : SourceNominalFrame
  deriving BEq

/-- Each actual governing target is retained independently. An instrumental
method may be shared by coordinated governing predicates only through the
actual attachment graph. The case concerns participation of the chosen
actor; other actual actors are retained in both frames, not discarded. -/
def SourceQuery.instrumentalPathways (source : NativeSentenceSource)
    (facts : InstrumentalPathwaysCase) : Except ConditionError (List InstrumentalPathwayReport) := do
  let some governingFrames := source.predicateFrames? | throw .invalidScope
  let .selected selectedParty := facts.party | throw .invalidScope
  let mut reports := []
  let mut participates := false
  for governing in governingFrames do
    let some actualSubjects := governing.subjectBindings? | throw .invalidScope
    let party := actualSubjects.filter (·.value == some selectedParty)
    if party.isEmpty then continue
    unless party.length == 1 do throw .invalidScope
    participates := true
    let some pathways := source.tree.instrumentalPathways? governing | throw .invalidScope
    if pathways.isEmpty then continue
    let some goal := governing.argumentAt? .obj | throw .invalidScope
    let targets := goal.nominalFrames
    unless !targets.isEmpty && targets.map (·.headBinding.optionalObject) == goal.bindings do
      throw .invalidScope
    let governingScope ← facts.toNativePredicateObservationCase.contextStatus source.tree governing
      (pathways.map (·.source))
    for target in targets do
      let observation := { facts.toNativePredicateObservationCase with
        scope := governingScope.and (facts.governing governing target) }
      for pathway in pathways do
        for frame in pathway.predicates do
          -- Exact source identities, not just the same actor's legal name.
          unless frame.subjectBindings? == some actualSubjects do throw .invalidScope
          let some report ← observation.assess source.tree frame (pathways.flatMap (·.predicates)) | throw .invalidScope
          reports := reports ++ [⟨report,pathway.marker,governing,target⟩]
  if participates && reports.isEmpty then throw .invalidScope
  return reports

/-- A selected normative position and its actual related performance are
independently assessed. The legal status comes only from the existing
condition plan and validated normative frame. Every factual event report
uses the same actual source observation reader as ordinary predications. -/
def SourceQuery.normativeObservations [ConditionEvidence.{u} Facts Input]
    (query : SourceQuery Component (RulePair.Rule (FactStatus × Input) SourceNormativeFrame FactStatus))
    (rule : RuleCase Facts) (facts : NativePredicateObservationCase) :
    Except ConditionError (FactStatus × List (CnLaw.NKind × List SourcePredicateObservationReport)) := do
  unless query.hasSelectedProvision && query.tree.matchesReading query.reading do throw .invalidScope
  let (status, frame) ← query.validatedNormativeFrame rule.scope rule.facts
  let governors := frame.positions.flatMap (·.contents)
  let reports ← frame.positions.mapM fun position => do
    let observed ← position.contents.mapM (fun content => facts.assess query.tree content governors)
    return (position.modality.value, observed.filterMap id)
  return (status, reports)

/-- Evidence about a specific performance governed by a general
normative position with an actual interpreted legal source requirement.
The condition provider may use ordinary qualified subjects or actual
source-resolved condition roles (including a separate occurrence trigger).
The caller supplies case facts, not the source instrument or action. -/
structure NormativePerformanceCase (Facts : Type) where
  scope : FactStatus
  subject : Facts
  procedure : SourcePredicateFrame → SourceBinding ObjectId → FactStatus
  performed : SourcePredicateFrame → FactStatus

/-- Legal duty, applicability of the separate procedure, and actual
performance are independent facts. The combined result never establishes
the duty from a positive performance or presumes a procedure is applicable. -/
structure NormativePerformanceReport where
  frame : SourcePredicateFrame
  duty : FactStatus
  procedure : FactStatus
  performance : FactStatus
  fulfilled : FactStatus
  deriving BEq

instance [ConditionEvidence.{u} Facts Input] : SourceQueryEvaluation.{u}
    (RulePair.Rule (FactStatus × Input) SourceNormativeFrame FactStatus) (NormativePerformanceCase Facts)
    (Except ConditionError (FactStatus × List (CnLaw.NKind × List NormativePerformanceReport))) where
  evaluate query facts := do
    let (status, frame) ← query.validatedNormativeFrame facts.scope facts.subject
    let reports : List (CnLaw.NKind × List NormativePerformanceReport) ← frame.positions.mapM fun position => do
      let contents : List NormativePerformanceReport ← position.contents.mapM fun content => do
        let some basis := content.legalBasisBinding? | throw .invalidScope
        let procedure := facts.procedure content basis
        let performance := facts.performed content
        let assessed := Observation.fulfillment status procedure performance
        return {
          frame := content
          duty := assessed.1
          procedure := assessed.2.1
          performance := performance
          fulfilled := assessed.2.2 }
      return (position.modality.value, contents)
    return (status, reports)

/-- A norm's actual holder and participants are evaluated separately
from the candidate's coverage by an independently interpreted scope.
The scope may belong to the governing or actual content predicate;
qualification frames remain with their own argument members. -/
structure ScopedNormativeCase (Facts : Type) where
  scope : FactStatus
  facts : Facts
  membership : EnumerationMembershipCase
  performed : SourceNormativeFrame → SourcePredicateFrame → SourceNominalFrame → ObjectId → FactStatus

instance [ConditionEvidence.{u} Facts Input] : SourceQueryEvaluation.{u}
    (RulePair.Rule (FactStatus × Input) SourceNormativeFrame FactStatus) (ScopedNormativeCase Facts)
    (Except ConditionError (FactStatus × FactStatus)) where
  evaluate query facts := do
    let (status, frame) ← query.validatedNormativeFrame facts.scope facts.facts
    let [position] := frame.positions | throw .invalidScope
    let [(owner, scope)] := ((frame.governing :: position.contents).eraseDups.flatMap fun content =>
      (content.arguments.flatMap (·.nominalFrames)).filterMap fun scope =>
        if scope.meanings.any (fun edge => (edge.modifier.projectMeaning? fun meaning => match meaning with
          | .enumerationExtent value => some value | _ => none).isSome) then some (content, scope) else none) | throw .invalidScope
    let membership ← query.tree.enumerationStatus scope facts.membership
    let quantifiers := scope.meanings.filterMap fun edge =>
      if edge.governed.source == scope.headBinding.source && edge.role == .det then
        edge.modifier.projectMeaning? SourceAtomicMeaning.quantifier?
      else none
    let applicable ← match quantifiers with
      | [] => pure (status.and membership)
      | [quantifier] => pure (Observation.onUniversal quantifier.value (status.and membership))
      | _ => throw .invalidScope
    return (applicable, facts.performed frame owner scope facts.membership.candidate)

/-- Observe fulfillment of the selected rule against the actual
predicate and its qualified direct object. The case provider supplies
the participant, facts about eligibility and performance, not source
node names, action IDs or an assembled argument tuple. -/
structure QualifiedNominalPerformanceCase where
  scope : FactStatus
  eligibility : QualifiedNominalEvidence
  performed : ObjectId → ObjectId → ObjectId → List ObjectId → FactStatus

instance [ConditionEvidence.{u} QualifiedNominalEvidence Input] :
    SourceQueryEvaluation.{u} (RulePair.Rule (FactStatus × Input) Effect FactStatus)
      QualifiedNominalPerformanceCase (Except ConditionError (Effect × FactStatus × FactStatus)) where
  evaluate query facts :=
    match query.tree.ruleOccurrence (sourceNode query.name) with
    | .error problem => .error problem
    | .ok (path, _, _) => do
      let some clausePath := query.tree.enclosingClauseAt? path | throw .invalidScope
      let some clause := query.tree.subtreeAt clausePath | throw .invalidScope
      let [predicate] := clause.children.filter (fun part =>
        part.value.cat.linguistic == some (.lex .VERB) && part.value.cat.dependency.isNone)
        | throw .invalidScope
      let some action := ClauseTree.predicateHead? predicate | throw .invalidScope
      let [target] := predicate.children.filter (fun part => part.value.cat.dependency == some .obj)
        | throw .invalidScope
      let some (object, modifiers) := ClauseTree.nominalWithQualifiers? target | throw .invalidScope
      let answer ← query.tree.queryRule query.model query.field facts.scope facts.eligibility (agreement := none)
      let observed := facts.performed facts.eligibility.participant action object modifiers
      let assessed := Observation.fulfillment answer.status .established observed
      return (answer.candidate.expected, assessed.1, assessed.2.2)

/-- A case supplies observations for the actual parties, qualifications,
legal provision and individual action. It cannot replace any source operand.
The implementation event is distinct from the selected action. -/
structure AuthorizedExerciseCase where
  scope : FactStatus
  actor : ObjectId
  qualify : ArgumentStructure.ThetaRole → SourceNominalFrame → FactStatus
  authority : ObjectId → ObjectId → ObjectId → FactStatus
  allows : ObjectId → FactStatus
  performed : ObjectId → ObjectId → FactStatus

structure AuthorizedExerciseConclusion where
  kind : CnLaw.NKind
  authorized : FactStatus
  exercised : FactStatus
  deriving BEq

/-- The actual typed oblique argument, rather than an author-supplied pair,
provides the qualification. Ambiguous or unmarked obliques must not silently
vanish from the authorization. -/
private def SourcePredicateFrame.exerciseQualifications? (frame : SourcePredicateFrame) :
    Option (List (ArgumentStructure.ThetaRole × SourceNominalFrame)) := do
  let mut qualifications := []
  for argument in frame.arguments do
    if argument.role == .obl then
      let some (_, some adposition) := argument.adposition | none
      match adposition.meaning with
      | some (.legalBasis .sourceRequired) => pure ()
      | some (.participantRole role) =>
        let .nominal [member] := argument.value | none
        let [nominal] := argument.nominalFrames | none
        guard (nominal.headBinding.source == member.source && some nominal.head == member.value)
        qualifications := qualifications ++ [(role, nominal)]
      | _ => none
    else guard ([.nsubj, .aux, .xcomp].contains argument.role)
  return qualifications

/-- Resolve the controlled actions and their actual coordination once;
legal power is not evidence that any action was performed. -/
private def ClauseTree.evaluateAuthorizedExercise? (tree : ClauseTree Component)
    (frame : SourcePredicateFrame) (facts : AuthorizedExerciseCase) :
    Option AuthorizedExerciseConclusion := do
  let kind ← frame.modality?
  guard ([CnLaw.NKind.permission, .power].contains kind)
  let actor ← frame.subjectBinding?.bind (·.value)
  let implementation ← frame.predicate
  let (law, provision) ← frame.legalProvision?
  let qualifications ← frame.exerciseQualifications?
  let path ← frame.clauseAt? .xcomp
  let some (node : ClauseTree Component) := tree.subtreeAt path | none
  let group ← node.value.cat.conditionGrouping
  let combine ← match group with
    | .any => some FactStatus.or
    | .all => some FactStatus.and
    | _ => none
  let modes ← tree.predicateFramesAt? path
  let actions ← modes.mapM (·.predicate)
  guard (!actions.isEmpty && actions.eraseDups.length == actions.length)
  guard (modes.all (fun mode => mode.arguments.all (fun arg => arg.role == .nsubj)))
  let scope := Observation.partyScope facts.scope actor facts.actor
  let shared := scope.and (FactStatus.all (qualifications.map fun (role, nominal) => facts.qualify role nominal))
  let (authorized, exercised) := RelationClaims.actionStatuses actions combine FactStatus.and
    (fun action => (shared.and (facts.authority law provision action)).and (facts.allows action))
    (facts.performed implementation)
  return ⟨kind, authorized, exercised⟩

/-- The authorization may be queried without relying on the interpretation
or well-formedness of a separate following legal consequence. -/
instance : SourceQueryEvaluation SourcePredicateFrame AuthorizedExerciseCase
    (Except ConditionError AuthorizedExerciseConclusion) where
  localOccurrence := true
  evaluate query facts := do
    unless query.tree.matchesReading query.reading do throw .invalidScope
    let some frame := query.tree.predicateFrameFor? (sourceNode query.name) | throw .invalidScope
    unless frame == query.value do throw .invalidScope
    let some result := query.tree.evaluateAuthorizedExercise? frame facts | throw .invalidScope
    return result

structure TriggeredConsequenceConclusion where
  exercise : AuthorizedExerciseConclusion
  kind : CnLaw.NKind
  predicate : ObjectId
  target : ObjectId
  due : FactStatus
  deriving BEq

/-- A legal consequence must be independently interpreted at the actual
coordinator between the two peer occurrences. A marker elsewhere in the
sentence, a bare conjunction or a second unrelated predicate is not a trigger. -/
private def ClauseTree.exerciseTrigger? (tree : ClauseTree Component)
    (prior next : SourcePredicateFrame) : Option CnLaw.NKind := do
  let parent := prior.source.take (prior.source.depth - 1)
  guard (parent == next.source.take (next.source.depth - 1))
  let left ← prior.source.toList.getLast?
  let right ← next.source.toList.getLast?
  guard (left < right)
  let some (node : ClauseTree Component) := tree.subtreeAt parent | none
  let [marker] := node.children.zipIdx.filterMap (fun (child, index) => do
    guard (left < index && index < right && child.children.isEmpty &&
      child.value.cat.linguistic == some (.lex .CCONJ))
    let binding ← sourceBindingOf (parent * ⟨[index]⟩) child.value
    let some (.normativeTrigger (.authorizedExercise kind)) := binding.meaning | none
    return kind) | none
  return marker

instance : SourceQueryEvaluation (List SourcePredicateFrame) AuthorizedExerciseCase
    (Except ConditionError TriggeredConsequenceConclusion) where
  localOccurrence := true
  evaluate query facts := do
    unless query.tree.matchesReading query.reading do throw .invalidScope
    let some frames := query.tree.predicateFramesFor? (sourceNode query.name) | throw .invalidScope
    unless frames == query.value do throw .invalidScope
    let [prior, next] := frames | throw .invalidScope
    let some kind := query.tree.exerciseTrigger? prior next | throw .invalidScope
    let some predicate := next.predicate | throw .invalidScope
    let some [target] := next.membersAt? .obj | throw .invalidScope
    let some result := query.tree.evaluateAuthorizedExercise? prior facts | throw .invalidScope
    return ⟨result, kind, predicate, target, result.exercised⟩

end CnLaw.Syntax

/-! The native source path supplies the acting holder, decision grounds and
target members. Independent legal rules decide who may make a particular
decision; case-specific competence and actual decision remain separate. -/
namespace CnLaw.Syntax
open CnLaw.Organization CnLaw.Objects CnLaw.EffectVerification

structure SourceDecisionBranch where
  frame : SourcePredicateFrame
  holder : SourceBinding (Option ObjectId)
  grounds : List SourceNominalMember
  targets : List SourceNominalMember
  deriving BEq

def SourceDecisionBranch.basis? (branch : SourceDecisionBranch) :
    Option ObjectId := do
  let kinds : List ObjectId ← branch.grounds.mapM fun member => member.headBinding.bind (·.value)
  let [basis] := kinds.eraseDups | none
  return basis

def SourceDecisionBranch.issuers? (branch : SourceDecisionBranch)
    (ownerRoles : List UD.DepRel) : Option (List ObjectRef) := do
  let owners ← branch.grounds.mapM fun member =>
    (member.ownerAlong? ownerRoles).bind SourceBinding.reference?
  guard (!owners.isEmpty && owners.eraseDups.length == owners.length)
  return owners

/-- One actual selected source; clause targets use the existing predicate
reader, not another descendant or surface-text search. Ambiguous direct
and complementary targets are not guessed. -/
def SourceQuery.decisionBranches? (source : NativeSentenceSource)
    (basisRole : UD.DepRel := .advmod)
    (ownerRoles : List UD.DepRel := [.nmod]) : Option (List SourceDecisionBranch) := do
  let frames ← source.predicateFrames?
  guard (!frames.isEmpty)
  frames.mapM fun frame => do
    let [holder] ← frame.memberBindingsAt? .nsubj | none
    guard (holder.value.isSome && frame.predicate.isSome &&
      ((frame.scopedModalities ++ frame.modalityBinding?.toList).map (·.value)).eraseDups == [.power])
    let basis ← frame.argumentAt? basisRole
    let grounds := basis.nominalStructure
    guard (!grounds.isEmpty && (grounds.map (·.headSource)).eraseDups.length == grounds.length)
    let targets : List SourceNominalMember ← (match frame.argumentAt? .obj, frame.clauseAt? .ccomp with
      | some direct, none => some direct.nominalStructure
      | none, some clause => do
        let [content] ← source.tree.predicateExtentFrames? clause false | none
        guard (content.predicate.isSome)
        pure (← content.argumentAt? .obj).nominalStructure
      | _, _ => none)
    guard (!targets.isEmpty && (targets.map (·.headSource)).eraseDups.length == targets.length &&
      targets.all fun member => member.headBinding.any (fun binding => binding.value.isSome))
    let branch : SourceDecisionBranch := ⟨frame,holder,grounds,targets⟩
    guard (branch.basis?.isSome && (branch.issuers? ownerRoles).isSome)
    return branch

/-- The independent law determines which projection is applicable: an
ordinary target, or the actual member's owner plus that member as an
office. The two are never inferred from a spelling or a positional tuple. -/
inductive DecisionTargetMode where
  | direct
  | owned (ownerRoles : List UD.DepRel)
  deriving BEq

/-- A separately interpreted competence policy is supplied at query time.
The actual listed source still bounds both issuer and target, and an
unavailable policy remains unavailable rather than a negative fact. -/
structure SourceDecisionAuthority where
  issuer : ObjectRef
  source : CnLaw.LawSource.SourceText
  grant : SourcePredicateFrame
  conditions : List (RoseTree (SelectedNode SourcePayloadBinding)) := []
  restrictions : List (RoseTree (SelectedNode SourcePayloadBinding)) := []

/-- A selected numbered authority already owns its exact source and
governed frame. Match the declared actual head and required target
identities inside that same grant; never search conditions, other
items or another edition for a missing target. -/
def numberedDecisionAuthorities?
    (model : LegalModel (NumberedAuthority NKind ObjectId SourcePayloadBinding ObjectId))
    (head : Lean.Name) (requiredTargets : List ObjectId) :
    Option (List SourceDecisionAuthority) := do
  let selected := model.expected.governedRows.flatMap fun (_, clauses) =>
    clauses.flatMap fun clause => clause.sourceFrames.filterMap fun frame =>
      if frame.head == some head then some (clause,frame) else none
  let [(clause,frame)] := selected | none
  let action ← frame.predicate
  guard (model.expected.mode == .power && clause.actions.contains action)
  let targets := clause.target.values.filterMap (fun node => node.binding.bind (·.identity))
  if requiredTargets.all targets.contains then
    return [⟨.object model.expected.actor, model.reading.source, frame, clause.conditions, clause.restrictions⟩]
  else return []

structure DecisionSourcePolicy where
  mode : SourceDecisionBranch → DecisionTargetMode
  authorized : SourceDecisionBranch → SourceNominalMember → Option (List SourceDecisionAuthority)

structure SourceBoundDecisionScope where
  scope : DecisionScope ObjectId ObjectId ObjectRef ObjectId
  authority : List SourceDecisionAuthority
  member : SourceNominalMember
  mode : DecisionTargetMode

def SourceBoundDecisionScope.office? (scope : SourceBoundDecisionScope) : Option ObjectId :=
  match scope.mode with
  | .direct => none
  | .owned _ => scope.member.headBinding.bind (·.value)

structure PreparedDecisionReading where
  holder : ObjectId
  basis : ObjectId
  issuers : List ObjectRef
  scopes : List SourceBoundDecisionScope

def SourceQuery.prepareDecisionReading? (source : NativeSentenceSource)
    (policy : DecisionSourcePolicy) (basisRole : UD.DepRel := .advmod)
    (ownerRoles : List UD.DepRel := [.nmod])
    (requestedAction : Option ObjectId := none) : Option PreparedDecisionReading := do
  let branches ← source.decisionBranches? basisRole ownerRoles
  let [holder] := (branches.filterMap (fun branch => branch.holder.value)).eraseDups | none
  let bases ← branches.mapM SourceDecisionBranch.basis?
  let [basis] := bases.eraseDups | none
  let issuers : List (List ObjectRef) ← branches.mapM (fun branch => branch.issuers? ownerRoles)
  let [mentioned] := issuers.eraseDups | none
  let selected := branches.filter fun branch =>
    requestedAction.all (fun action => branch.frame.predicate == some action)
  let scopes ← selected.mapM fun branch => do
    let action ← branch.frame.predicate
    branch.targets.mapM fun member => do
      let key ← member.headBinding.bind (·.value)
      let allowed ← policy.authorized branch member
      let routes := allowed.filter fun authority =>
        mentioned.contains authority.issuer && authority.grant.predicate.isSome
      let bodies := routes.map (·.issuer)
      guard (bodies.eraseDups.length == bodies.length)
      let scope := match policy.mode branch with
        | .direct => some (DecisionScope.forIssuers action [key] bodies)
        | .owned roles => do
          let owner ← (member.ownerAlong? roles).bind (·.value)
          return DecisionScope.forOffices action [owner] (bodies.map fun body => (body,[key]))
      return ⟨← scope, routes, member, policy.mode branch⟩
  return ⟨holder,basis,mentioned,scopes.flatten⟩

/-- This invokes the existing evidence conjunction and scope test. Competence
and actual decision receive the identical occurrence, object, time and
basis; no second evaluation implementation or author model is introduced. -/
def PreparedDecisionReading.assess {Subject Record Occasion : Type}
    (reading : PreparedDecisionReading)
    (claimant action : ObjectId) (office : Option ObjectId)
    (kind : ObjectId) (subject : Subject) (record : Record) (occasion : Occasion)
    (issuer : ObjectRef)
    (competent : SourceDecisionAuthority → ObjectRef → Occasion → ObjectId → Option ObjectId →
      ObjectId → Subject → Record → ObjectId → FactStatus)
    (decided : ObjectRef → Occasion → ObjectId → Option ObjectId → ObjectId →
      Subject → Record → ObjectId → FactStatus) : FactStatus :=
  let resolved := reading.scopes.filter fun scope => scope.scope.covers action kind issuer office
  let routes := resolved.flatMap fun scope => scope.authority.filter (·.issuer == issuer)
  decisionBasedExercise (reading.scopes.map (·.scope)) (claimant == reading.holder) action kind issuer office
    (issuer,occasion,action,office,kind,subject,record,reading.basis)
    (fun (i,t,a,o,k,v,d,b) =>
      match routes with
      | [route] => competent route i t a o k v d b
      | _ => .undetermined)
    (fun (i,t,a,o,k,v,d,b) => decided i t a o k v d b)

end CnLaw.Syntax
