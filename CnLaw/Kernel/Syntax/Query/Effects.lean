import CnLaw.Kernel.Syntax.Query.SourceQueries.Predicates

/-! Observation of legal effects and reusable structured action relations. -/
namespace CnLaw.Syntax

open CnLaw.Organization
open Objects (ObjectId)

/-- Observations of a selected actual predicate's local context, object,
and individual source qualifications. Contextual observations are about
the complete stated occurrence; they do not create legal applicability
conditions merely because a grammatical dependent exists. -/
structure NativePredicateObservationCase where
  party : ObjectId
  scope : FactStatus
  context : SourcePredicateFrame → SourceArgumentBinding → List SourceNominalPredicateGroup → FactStatus
  performed : SourcePredicateFrame → SourceNominalFrame → FactStatus
  qualification : SourcePredicateFrame → SourceNominalQualification → FactStatus

structure SourcePredicateTargetReport where
  target : SourceNominalFrame
  observation : FactStatus
  /-- Distinct actual qualifications are independently observable evidence.
  A shared center noun does not collapse their source occurrences. -/
  qualifications : List NormativeMemberReport
  deriving BEq

structure SourcePredicateObservationReport where
  frame : SourcePredicateFrame
  applicability : FactStatus
  targets : List SourcePredicateTargetReport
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
    (tree : ClauseTree Component) (frame : SourcePredicateFrame) :
    Except ConditionError (Option SourcePredicateObservationReport) := do
  let some actualSubjects := frame.subjectBindings? | throw .invalidScope
  let party := actualSubjects.filter (·.value == some facts.party)
  if party.isEmpty then return none
  unless party.length == 1 do throw .invalidScope
  let some members := frame.argumentAt? .obj | throw .invalidScope
  let targets := members.nominalFrames
  unless !targets.isEmpty && targets.map (·.headBinding.optionalObject) == members.bindings do
    throw .invalidScope
  let applicability ← facts.contextStatus tree frame
  let targets := targets.map fun target =>
    ({ target
       observation := applicability.and (facts.performed frame target)
       qualifications := target.qualifications.map (fun edge =>
         ⟨edge.modifier.optionalObject, applicability.and (facts.qualification frame edge)⟩) }
       : SourcePredicateTargetReport)
  return some ⟨frame,applicability,targets⟩

/-- Ask about the actual predications of one selected legal sentence,
retaining independent local contexts even when actions share a subject. -/
def NativeSentenceSource.predicateObservations (source : NativeSentenceSource)
    (facts : NativePredicateObservationCase) : Except ConditionError (List SourcePredicateObservationReport) := do
  unless source.tree.matchesReading source.reading do throw .invalidScope
  let some frames := source.tree.predicateExtentFrames? ⟨[]⟩ false | throw .invalidScope
  return (← frames.mapM (facts.assess source.tree)).filterMap id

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
def NativeSentenceSource.instrumentalPathways (source : NativeSentenceSource)
    (facts : InstrumentalPathwaysCase) : Except ConditionError (List InstrumentalPathwayReport) := do
  unless source.tree.matchesReading source.reading do throw .invalidScope
  let some governingFrames := source.tree.predicateExtentFrames? ⟨[]⟩ false | throw .invalidScope
  let mut reports := []
  let mut participates := false
  for governing in governingFrames do
    let some actualSubjects := governing.subjectBindings? | throw .invalidScope
    let party := actualSubjects.filter (·.value == some facts.party)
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
          let some report ← observation.assess source.tree frame | throw .invalidScope
          reports := reports ++ [⟨report,pathway.marker,governing,target⟩]
  if participates && reports.isEmpty then throw .invalidScope
  return reports

/-- Run one source rule for the directly selected objects. The case scope
and classification are shared; a qualification must be observed separately
for every object. Keep the effect even when an observation is unresolved. -/
def Observation.qualifiedMembers
    (rule : RulePair.Rule (FactStatus × Classification × FactStatus) Effect FactStatus)
    (members : List ObjectId) (qualification : ObjectId)
    (scope : FactStatus) (classification : Classification) (observe : ObjectId → ObjectId → FactStatus) :
    List (Effect × ObjectId × FactStatus) :=
  members.map fun member =>
    (rule.effect, member, rule.activeStatus (scope, classification,
      Observation.read (qualification, member) observe))

/-- A classified action has a recipient and may concern a separate object.
The recipient is not an automatic interpretation of every nominal modifier;
a collection explicitly selects this common legal member type. -/
structure Observation.ClassifiedAction where
  action : ObjectId
  recipient : ObjectId
  detail : Option ObjectId
  deriving DecidableEq

instance : Coe (ObjectId × ObjectId) Observation.ClassifiedAction :=
  ⟨fun (action, recipient) => ⟨action, recipient, none⟩⟩

/-- A qualified object is already interpreted by its own nominal model.
In the explicitly classified action reading its attributed recipient supplies
the class and the focal object remains the independent detail. -/
instance : Coe (ObjectId × Objects.PropertyAttribution ObjectId ObjectId)
    Observation.ClassifiedAction :=
  ⟨fun (action, target) => ⟨action, target.property, some target.subject⟩⟩

instance : Observation Observation.ClassifiedAction
    (ObjectId → ObjectId → Option ObjectId → FactStatus) where
  read member evidence := evidence member.action member.recipient member.detail

/-- Read the eligibility of each action's own classified recipient. Details
of performance are preserved on the source action and do not decide eligibility. -/
abbrev Observation.classifiedActions
    (actions : List Observation.ClassifiedAction) (scope : FactStatus)
    (eligible : ObjectId → FactStatus) : List (ObjectId × FactStatus) :=
  Observation.forMembers scope actions (fun member => (member.action, member.recipient)) eligible

/-- An observed action governing source-ordered groups of named members. -/
structure Observation.Grouped where
  action : ObjectId
  groups : List (ObjectId × List ObjectId)

def Observation.Grouped.members (model : Observation.Grouped) : List (ObjectId × ObjectId) :=
  model.groups.flatMap fun (group, members) => members.map fun member => (member, group)

def Observation.Grouped.forMember (model : Observation.Grouped) (scope : FactStatus)
    (evidence : ObjectId → FactStatus) : List (ObjectId × FactStatus) :=
  Observation.forMembers scope model.members (fun (member, _) => (member, member)) evidence

def Observation.Grouped.forParty (model : Observation.Grouped) (party : ObjectId)
    (scope : FactStatus) (actual : ObjectId) (evidence : ObjectId → ObjectId → ObjectId → FactStatus) :
    List (ObjectId × FactStatus) :=
  Observation.forMembers (Observation.partyScope scope party actual) model.members
    (fun (member, group) => (member, (model.action, group, member))) evidence

/-- Apply a rule to the same two source classes and directed legal boundary
as the queried conduct. An unsupported reading leaves the query unresolved. -/
def Observation.onBoundRelation
    (rule : RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus) Effect FactStatus)
    (classes : ObjectId × ObjectId) (action : ObjectId)
    (target : Objects.PropertyAttribution ObjectId (ObjectId × Boundary))
    (supports : Bool) (scope : FactStatus) (classify : ObjectId → FactStatus)
    (observe : ObjectId → ObjectId → ObjectId → Boundary → FactStatus) : FactStatus :=
  ((CompiledCondition.ofRule rule).underReading supports).evaluate
    (scope, classify classes.1, classify classes.2,
      observe action target.subject target.property.1 target.property.2)

/-- Source interpretation is an independent precondition of assessment.
Even conclusive case evidence cannot supply a missing interpretation. -/
abbrev Observation.onReading (supported : Bool) (assessment : FactStatus) : FactStatus :=
  (CompiledCondition.fact.underReading supported).evaluate assessment

/-- The selected universal reading licenses this assessment. An unsupported
quantifier leaves it unresolved even when the evidence could decide the case. -/
abbrev Observation.onUniversal (quantifier : LegalModel.ScopeQuantifier)
    (assessment : FactStatus) : FactStatus :=
  Observation.onReading (quantifier == .universal) assessment

/-- Keep the selected rule and a report computed by that same rule together. -/
abbrev Observation.ruleWithReport (rule : RulePair.Rule Facts Effect FactStatus)
    (report : RulePair.Rule Facts Effect FactStatus → Report) : RulePair.Rule Facts Effect FactStatus × Report :=
  (rule, report rule)

/-- The class quantifier governs membership in that branch. One established
branch is sufficient; an unsupported quantifier leaves that branch unresolved. -/
def Observation.universalClassMembership (classes : List (LegalModel.ScopeQuantifier × ObjectId))
    (belongs : ObjectId → FactStatus) : FactStatus :=
  FactStatus.any <| classes.map fun (quantifier, category) =>
    Observation.onUniversal quantifier (belongs category)

/-- A norm can supply claims for multiple directed objects. Preserve the
distinction between unresolved applicability and a known empty result. -/
def Observation.directedConclusions (objects : List ObjectId) (effect : Effect)
    (supported : Bool) (status : FactStatus) : Option (List (Objects.PropertyAttribution ObjectId Effect)) :=
  match (CompiledCondition.fact.underReading supported).evaluate status with
  | .undetermined => none
  | .negated => some []
  | .established => some (objects.map fun object => ⟨object, effect⟩)

/-- The two identifiers follow the evidence interface's argument order.
Bind them once across the independent observations of that occurrence. -/
def Observation.inOccurrence [Observation (First × ObjectId × Args) Reader]
    (context : First × ObjectId) (keys : Args) (evidence : Reader) : FactStatus :=
  Observation.read (context.1, context.2, keys) evidence

/-- Retain the applicability and both raw reports for one case. Each
report keeps its own ordered operands and evidence reader. -/
def Observation.independentReports
    [Observation (First × ObjectId × Left) LeftReader]
    [Observation (First × ObjectId × Right) RightReader]
    (context : First × ObjectId) (applicable : FactStatus)
    (left : Left) (leftReader : LeftReader)
    (right : Right) (rightReader : RightReader) : FactStatus × FactStatus × FactStatus :=
  (applicable, Observation.inOccurrence context left leftReader,
    Observation.inOccurrence context right rightReader)

/-- Refine general applicability with the case conditions, and preserve
raw performance independently of fulfillment of the resulting requirement. -/
def Observation.assessPerformance (general : FactStatus) (conditions : List FactStatus)
    (performance : FactStatus) : FactStatus × FactStatus × FactStatus :=
  let applicable := conditions.foldl FactStatus.and general
  (applicable, performance, applicable.and performance)

/-- Evidence about a specific performance governed by a general
normative position with an actual interpreted legal source requirement.
The caller supplies case facts, not the source instrument or action. -/
structure NormativePerformanceCase where
  scope : FactStatus
  subject : QualifiedNominalEvidence
  authority : ObjectId → FactStatus
  applicable : SourcePredicateFrame → FactStatus
  performed : SourcePredicateFrame → FactStatus

instance [ConditionEvidence.{u} QualifiedNominalEvidence Input] : SourceQueryEvaluation.{u}
    (RulePair.Rule (FactStatus × Input) SourceNormativeFrame FactStatus) NormativePerformanceCase
    (Except ConditionError (FactStatus × List (CnLaw.NKind × List (FactStatus × FactStatus × FactStatus)))) where
  evaluate query facts := do
    let (status, frame) ← query.validatedNormativeFrame facts.scope facts.subject
    let reports ← frame.positions.mapM fun position => do
      let contents ← position.contents.mapM fun content => do
        let some basis := content.legalBasisBinding? | throw .invalidScope
        return Observation.assessPerformance status
          [facts.authority basis.value, facts.applicable content] (facts.performed content)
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

/-- Read the classification and dated record for the same subject.
Keep both observations independent so the consuming rule can evaluate them
in its own scope. -/
abbrev Observation.subjectFactsAt
    [Observation (ObjectId × Class) ClassReader]
    [Observation (Time × ObjectId × Key) RecordReader]
    (category : Class) (key : Key)
    (instant : Time) (subject : ObjectId) (scope : FactStatus)
    (classify : ClassReader) (record : RecordReader) : FactStatus × FactStatus × FactStatus :=
  (scope, Observation.read (subject, category) classify,
    Observation.inOccurrence (instant, subject) key record)

/-- Apply the selected rule with its own ordering of the two observations. -/
abbrev Observation.subjectQualificationAt
    [Observation (ObjectId × Class) ClassReader]
    [Observation (Time × ObjectId × Key) RecordReader]
    (rule : RulePair.Rule (FactStatus × FactStatus × FactStatus) Effect FactStatus)
    (order : FactStatus × FactStatus → FactStatus × FactStatus)
    (category : Class) (key : Key)
    (instant : Time) (subject : ObjectId) (scope : FactStatus)
    (classify : ClassReader) (record : RecordReader) : FactStatus :=
  rule.activeStatus (scope, order
    (Observation.subjectFactsAt category key instant subject scope classify record).2)

/-- Evaluate the selected rule for each source member. Membership and evidence
operands can depend on its actual effect. -/
abbrev Observation.memberStatuses (rule : RulePair.Rule Facts Effect FactStatus)
    (members : Effect → List Member) (facts : Effect → Member → Facts) :
    List (Effect × Member × FactStatus) :=
  (members rule.effect).map fun member => (rule.effect, member, rule.activeStatus (facts rule.effect member))

/-- Use the actual rule's effect members and one applicability status. -/
abbrev Observation.sharedApplicability (rule : RulePair.Rule Facts Effect FactStatus)
    (members : Effect → List Member) (facts : Facts) : List (Member × FactStatus) :=
  let applies := rule.activeStatus facts
  (members rule.effect).map (·, applies)

/-- Each member has its own applicability and raw evidence. The binding
supplies the same operands to both queries. -/
def Observation.assessMembers [Observation Args Reader]
    (members : List Member) (bind : Member → Key × Args)
    (applicable : Member → Args → FactStatus) (performed : Reader) :
    List (Key × FactStatus × FactStatus) :=
  members.map fun member =>
    let (key, args) := bind member
    (key, applicable member args, Observation.read args performed)

/-- A rule can establish the same applicability for multiple members while
performance evidence remains specific to each member. -/
abbrev Observation.assessSharedRule [Observation Args Reader]
    (rule : RulePair.Rule Facts Effect FactStatus) (facts : Facts)
    (members : List Member) (bind : Member → Key × Args) (performed : Reader) :
    List (Key × FactStatus × FactStatus) :=
  let applies := rule.activeStatus facts
  Observation.assessMembers members bind (fun _ _ => applies) performed

/-- Assess source-ordered actions. The binding gives each reported member its
own ordered evidence operands. Applicability and raw observation remain
separately available. -/
def Observation.actionsBy [Observation Args Reader]
    (actions : List Member) (scope : FactStatus) (bind : Member → Key × Args)
    (basis : Option Reader) (performed : Reader) :
    List (Key × FactStatus × FactStatus) :=
  Observation.assessMembers actions bind
    (fun _ args => scope.and (basis.elim .established (Observation.read args))) performed

def Observation.eventActionsBy [Observation (ObjectId × ObjectId × Args) Reader]
    (actions : List Member) (context : ObjectId × ObjectId) (scope : FactStatus)
    (bind : Member → Key × Args) (basis : Option Reader) (performed : Reader) :
    List (Key × FactStatus × FactStatus) :=
  Observation.actionsBy actions scope
    (fun action =>
      let (key, args) := bind action
      (key, context.1, context.2, args)) basis performed

def Observation.eventActions [Observation (ObjectId × ObjectId × Args) Reader]
    (actions : List Args) (context : ObjectId × ObjectId) (scope : FactStatus)
    (basis : Option Reader) (performed : Reader) :
    List (Args × FactStatus × FactStatus) :=
  Observation.eventActionsBy actions context scope (fun action => (action, action)) basis performed

/-- The qualifying relation keeps its source orientation, independently of
which participant owes the action and which participant receives it. -/
def Observation.relativeActionsAt
    (rule : RulePair.Rule (FactStatus × FactStatus × FactStatus) (Effect × List ObjectId) FactStatus)
    (qualification : ObjectId) (relationOrder : ObjectId × ObjectId → ObjectId × ObjectId)
    (event actor recipient : ObjectId) (scope : FactStatus)
    (relation qualify : ObjectId → ObjectId → ObjectId → FactStatus)
    (performed : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :
    List (ObjectId × FactStatus × FactStatus) :=
  let (subject, object) := relationOrder (actor, recipient)
  let related := Observation.inOccurrence (event, subject) object relation
  let qualified := Observation.inOccurrence (event, object) qualification qualify
  let due := rule.activeStatus (scope, qualified, related)
  (Observation.eventActions (rule.effect.2.map (·, recipient)) (event, actor) due none performed).map
    fun ((action, _), applies, observed) => (action, applies, observed)

/-- Applicability, procedural evidence, and fulfilled performance retain
their own results, even when the remaining inputs describe the same occurrence. -/
def Observation.fulfillment (duty procedure performance : FactStatus) :
    FactStatus × FactStatus × FactStatus :=
  (duty, procedure, duty.and (procedure.and performance))

/-- Check the selected occurrence. All observations use the same actor and
event, but class membership is an independent observation of the actor. -/
def Observation.fulfillmentAt
    [Observation (ObjectId × Subject) SubjectReader]
    [Observation (ObjectId × ObjectId × Trigger) TriggerReader]
    [Observation.ProvisionReference Basis]
    [Observation (ObjectId × ObjectId × Performance) PerformanceReader]
    [Observation (ObjectId × ObjectId × Manner) MannerReader]
    (query : SourceQuery Component (RulePair.Rule (FactStatus × (ObjectId → FactStatus)) Effect FactStatus))
    (subject : Subject) (trigger : Trigger) (basis : Basis) (performance : Performance) (manner : Manner)
    (scope : FactStatus) (actor event : ObjectId) (classify : SubjectReader)
    (occurred : TriggerReader) (authorized : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (performed : PerformanceReader)
    (qualified : MannerReader) : Except ConditionError (FactStatus × FactStatus × FactStatus) := do
  let duty ← query.subjectTriggerStatus scope
    (fun _ => Observation.read (actor, subject) classify)
    (fun _ => Observation.inOccurrence (actor, event) trigger occurred)
  let basisEvidence := match Observation.ProvisionReference.operands basis with
    | some (law, provision) => authorized actor event law provision
    | none => .undetermined
  let act := Observation.inOccurrence (actor, event) performance performed
  return Observation.fulfillment duty basisEvidence (act.and (Observation.inOccurrence (actor, event) manner qualified))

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

/-- A classification-based duty can be assessed against one observed act
and its source operands without treating performance as a premise of duty. -/
def Observation.performanceOf [Observation (ObjectId × Action × Basis) Reader]
    (rule : RulePair.Rule (FactStatus × Eligible) Effect FactStatus) (action : Action) (basis : Basis)
    (scope : FactStatus) (actor : ObjectId) (eligible : Eligible) (performed : Reader) :
    Effect × FactStatus × FactStatus :=
  let assessed := Observation.fulfillment (rule.activeStatus (scope, eligible)) .established
    (Observation.read (actor, action, basis) performed)
  (rule.effect, assessed.1, assessed.2.2)

/-- One implementation case with its source report key, ordered conduct
operands and independently required facts. Both kinds of indexed facts are
read in the same actor context. -/
structure Observation.ActionEvidence (Qualification : Type) where
  action : ObjectId
  report : ObjectId
  object : ObjectId
  participant : ObjectId
  qualifications : List Qualification := []

def Observation.ActionEvidence.assess [Observation (ObjectId × Qualification) Reader]
    (rows : List (Observation.ActionEvidence Qualification)) (scope : FactStatus)
    (actor : ObjectId) (conduct : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (qualifies : Reader) : List (ObjectId × ObjectId × FactStatus) :=
  rows.map fun row =>
    (row.action, row.report, scope.and (Observation.read (actor, row.action, row.object, row.participant) conduct
      |>.and (FactStatus.all (row.qualifications.map fun keys => Observation.read (actor, keys) qualifies))))

/-- A coordinated requirement contributes its report keys independently of
evidence needed for the implementation of that requirement. -/
structure Observation.ActionPlan where
  requirements : List (Option NKind × ObjectId)
  implementation : List (Observation.ActionEvidence (ObjectId × ObjectId × ObjectId)) := []

/-- The selected interpretation asks for implementation of each
qualification of one actual nominal head. The source supplies arbitrarily
many qualifications; this operation does not guess them from object names. -/
def Observation.ActionPlan.implementationOf (action : ObjectId) (target : SourceNominalFrame) :
    Observation.ActionPlan :=
  ⟨[(none, target.head)], target.qualifiers.map fun qualifier =>
    ⟨action, qualifier, target.head, qualifier, []⟩⟩

/-- The lexical compounds describe aspects of the governed system;
its nominal modifiers qualify the participant that receives those aspects.
Nested qualifiers stay attached to their own nominal head. -/
def Observation.ActionPlan.qualifiedAspects (action : ObjectId)
    (target : SourceNominalFrame) : Observation.ActionPlan :=
  let direct := target.directQualifications
  let aspects := direct.filterMap fun edge =>
    if edge.role == .compound then some edge.modifier.value else none
  let participants := direct.filter (·.role == .nmod)
  let qualifications := participants.flatMap fun participant =>
    target.qualifications.filterMap fun edge =>
      if edge.governed.source == participant.modifier.source then
        some (edge.modifier.value, participant.modifier.value)
      else none
  ⟨aspects.map (fun aspect => (none, aspect)),
    aspects.map fun aspect => ⟨action, aspect, target.head, aspect,
      qualifications.map fun (role, participant) => (aspect, role, participant)⟩⟩

def Observation.ActionPlan.improvement (manner action : ObjectId) (targets : List (ObjectId × ObjectId)) :
    Observation.ActionPlan :=
  ⟨targets.map (fun (_, target) => (none, target)),
    targets.map fun (work, target) => ⟨action, work, target, work, [(action, target, manner)]⟩⟩

def Observation.ActionPlan.purpose (kind : NKind) (target : ObjectId) : Observation.ActionPlan :=
  ⟨[(some kind, target)], []⟩

def Observation.ActionPlan.responsibilities
    (plans : List Observation.ActionPlan) (defaultKind : NKind) (status : FactStatus) : List (NKind × ObjectId × FactStatus) :=
  plans.flatMap fun plan => plan.requirements.map fun (kind, target) => (kind.getD defaultKind, target, status)

def Observation.ActionPlan.assess (plans : List Observation.ActionPlan)
    (classification : ObjectId × ObjectId) (scope : FactStatus)
    (actor : ObjectId) (classify : ObjectId → ObjectId → ObjectId → FactStatus)
    (conduct qualifies : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :
    List (ObjectId × ObjectId × FactStatus) :=
  Observation.ActionEvidence.assess (plans.flatMap (·.implementation))
    (scope.and (Observation.read (actor, classification) classify)) actor conduct qualifies

/-- A predicate's directed object and its participant have different
evidence roles. A coordinate object has separately reported alternatives;
qualifications stay attached to the object that supplies them. -/
structure Observation.ActionTarget where
  objects : List ObjectId
  participant : ObjectId
  qualifiers : List ObjectId := []
  reportObjects : Bool := false

def Observation.ActionTarget.direct (object participant : ObjectId) : Observation.ActionTarget :=
  ⟨[object], participant, [], false⟩

def Observation.ActionTarget.alternatives (objects : List ObjectId) (participant : ObjectId) :
    Observation.ActionTarget :=
  ⟨objects, participant, [], true⟩

def Observation.ActionTarget.modified (participant qualifier object : ObjectId) :
    Observation.ActionTarget :=
  ⟨[object], participant, [qualifier], false⟩

/-- An action and its own manner, independent of the qualifications of its object. -/
structure Observation.QualifiedAction where
  action : ObjectId
  target : Observation.ActionTarget
  manner : List ObjectId := []

def Observation.QualifiedAction.direct (action : ObjectId) (target : Observation.ActionTarget) :
    Observation.QualifiedAction :=
  ⟨action, target, []⟩

def Observation.QualifiedAction.withManner
    (manner action : ObjectId) (target : Observation.ActionTarget) : Observation.QualifiedAction :=
  ⟨action, target, [manner]⟩

def Observation.QualifiedAction.forParticipant (manner participant action : ObjectId) :
    Observation.QualifiedAction :=
  Observation.QualifiedAction.withManner manner action (.direct participant participant)

def Observation.QualifiedAction.mannerKeys (actions : List Observation.QualifiedAction) :
    List (ObjectId × ObjectId) :=
  actions.flatMap fun action => action.manner.map fun key => (action.action, key)

def Observation.QualifiedAction.responsibilities
    (actions : List Observation.QualifiedAction) (kind : NKind)
    (eligibility : FactStatus → (ObjectId → FactStatus) → FactStatus)
    (scope : FactStatus) (classify : ObjectId → FactStatus) :
    List (NKind × ObjectId × FactStatus) :=
  let active := eligibility scope classify
  actions.flatMap fun action =>
    let subjects := if action.target.reportObjects then action.target.objects else [action.action]
    subjects.map fun subject => (kind, subject, active)

def Observation.QualifiedAction.assess
    (actions : List Observation.QualifiedAction)
    (eligibility : FactStatus → (ObjectId → FactStatus) → FactStatus)
    (scope : FactStatus) (person : ObjectId) (classify : ObjectId → ObjectId → FactStatus)
    (conduct : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (qualifies : ObjectId → ObjectId → ObjectId → FactStatus) :
    List (ObjectId × ObjectId × FactStatus) :=
  let active := eligibility scope (classify person)
  let rows := actions.flatMap fun action =>
    let qualifications := (action.manner ++ action.target.qualifiers).map fun key => (action.action, key)
    action.target.objects.map fun object =>
      (⟨action.action, object, object, action.target.participant, qualifications⟩ :
        Observation.ActionEvidence (ObjectId × ObjectId))
  Observation.ActionEvidence.assess rows active person conduct qualifies

/-- Coordinated duties can share one qualified target. Query its scope
and evidence once, then return the same assessment for each source action. -/
def Observation.dutiesFor (actions : List ObjectId)
    (goal : Objects.PropertyAttribution ObjectId ObjectId) (scope : FactStatus)
    (classify : ObjectId → FactStatus) (evidence : ObjectId → ObjectId → FactStatus) :
    List (NKind × ObjectId × FactStatus) :=
  let within := scope.and (Observation.read goal.subject classify)
  let status := within.and (Observation.read (goal.subject, goal.property) evidence)
  actions.map fun action => (.duty, action, status)

/-- Coordinated duties share one classified target, but each action must
have its own evidence for the same implementation and legal basis. -/
def Observation.dutiesWithIndividualBasis (actions : List ObjectId)
    (target implementation basis : ObjectId) (scope : FactStatus)
    (classify : ObjectId → FactStatus)
    (prove : ObjectId → ObjectId → ObjectId → FactStatus) :
    List (NKind × ObjectId × FactStatus) :=
  let within := scope.and (Observation.read target classify)
  (Observation.forMembers within actions (fun action => (action, (implementation, action, basis))) prove)
    |>.map (fun (action, status) => (.duty, action, status))

/-- Compose an explicitly modeled normative kind with the existing typed
focal object. No author-side repetition of that object is needed. -/
instance : PhraseComposition ObjectId NKind (NKind × ObjectId) :=
  ⟨fun object kind => (kind, object)⟩

/-- A modality governs the action and its object. Keep one target as a
singleton so the same query can inspect each member of a coordination. -/
instance : PhraseComposition NKind (ObjectId × List ObjectId)
    (RulePair.Rule (FactStatus × FactStatus) (NKind × ObjectId × List ObjectId) FactStatus) where
  apply kind act := scopedRule (kind, act)

instance : PhraseComposition NKind (ObjectId × ObjectId)
    (RulePair.Rule (FactStatus × FactStatus) (NKind × ObjectId × List ObjectId) FactStatus) where
  apply kind act := PhraseComposition.apply kind (act.1, [act.2])

/-- An explicit modality on a predicate with a unique object subject.
    Keep qualifications in the effect, independent of actor matching. -/
instance : PhraseComposition (ObjectId × Actions × Target) NKind
    (RulePair.Rule (FactStatus × ObjectId) (NKind × Actions × Target) FactStatus) where
  apply args kind := scopedRule (kind, args.2.1, args.2.2) fun who =>
    FactStatus.ofBool (who == args.1)

namespace RelationClaims

/-- Two source-ordered members share the same interpreted relation to their head.
The coordination records directions of composition, independently of membership facts. -/
def coordinatedDuring (window : TemporalValidity.ProvisionWindow) (reading : LegalModel.ConceptReading)
    (clock : TemporalValidity.EditionClock Instant) (head : Identity) (kind : Kind)
    (members : Member × Member) :
    Objects.PropertyCoordination Identity (LegalModel.TemporalRelation Instant Identity Kind Member) :=
  let member := LegalModel.TemporalRelation.during window clock reading head kind
  ⟨head, member members.1, member members.2⟩

/-- The reference role is separate from the direction in which observations
may be recorded. Symmetry is an interpretation, never a lexical default. -/
inductive Orientation where
  | directed | symmetric
  deriving DecidableEq, BEq

structure RelationalModifier where
  reference : SourcePredicateFrame
  orientation : Orientation
  key : ObjectId
  deriving BEq

abbrev QualifiedObject := Objects.PropertyAttribution ObjectId RelationalModifier

instance : PhraseComposition ObjectId RelationalModifier QualifiedObject :=
  ⟨Objects.PropertyAttribution.mk⟩

/-- Merge observations of one proposition. Reversal is not an extra premise.
Silence adds no evidence and conflicting observations fail closed. -/
def qualification (target : QualifiedObject)
    (observe : ObjectId → ObjectId → ObjectId → FactStatus) : FactStatus :=
  let p := target.property
  match (p.reference.singleBindingAt? .obl).bind (·.value) with
  | none => .undetermined
  | some reference =>
    let direct := observe target.subject p.key reference
    if p.orientation == .directed then direct else
    match direct, observe reference p.key target.subject with
    | .undetermined, other | other, .undetermined => other
    | a, b => if a == b then a else .undetermined

def qualificationAt (target : QualifiedObject) (evidence : EvidenceAt Instant) : FactStatus :=
  let p := target.property
  match p.reference.predicate, (p.reference.singleBindingAt? .obl).bind (·.value) with
  | some role, some reference =>
    let roles := fun (a b : ObjectId) => [((⟨"role.subject"⟩ : ObjectId), a), (role, b)]
    let direct := roles target.subject reference
    let reverse := roles reference target.subject
    -- Select both directions before collapsing evidence. A conflict on
    -- one side must not look like silence when the reverse side agrees.
    let relevant := evidence.records.filter fun record =>
      record.matchesRoles direct || (p.orientation == .symmetric && record.matchesRoles reverse)
    (({ evidence with records := relevant }.answer p.key []).map FactStatus.ofBool).getD .undetermined
  | _, _ => .undetermined

/-- A modifier restricts the object of performance. It cannot switch the
duty off. Action observations are distinct from complete performance. -/
abbrev performance (rule : RulePair.Rule Facts (NKind × List ObjectId × QualifiedObject) FactStatus)
    (facts : Facts) (actions : ObjectId → ObjectId → FactStatus)
    (observe : ObjectId → ObjectId → ObjectId → FactStatus)
    (requirements : QualifiedObject → List FactStatus := fun _ => []) :=
  let (kind, steps, target) := rule.effect
  let due := if kind == NKind.duty then rule.activeStatus facts else FactStatus.undetermined
  let observations := steps.map fun step => (step, due.and (actions step target.subject))
  let standard := due.and ((requirements target).foldr FactStatus.and (qualification target observe))
  (due, observations, standard, standard.and (FactStatus.all (observations.map Prod.snd)))

/-- Evaluate alternatives separately before aggregating their effects. The
observation of one action cannot establish performance of another. -/
def actionStatuses (actions : List Action)
    (combine onExercise : FactStatus → FactStatus → FactStatus)
    (applies performed : Action → FactStatus) : FactStatus × FactStatus :=
  let observe := fun action =>
    let allowed := applies action
    (allowed, onExercise allowed (performed action))
  match actions.map observe with
  | [] => (FactStatus.negated, FactStatus.negated)
  | first :: rest =>
    rest.foldl (fun summary (allowed, due) =>
      (combine summary.1 allowed, combine summary.2 due)) first

def actionConclusions (actions : List Action) (authorization : Authorization)
    (consequence : Consequence) (target : Target)
    (combine onExercise : FactStatus → FactStatus → FactStatus)
    (applies performed : Action → FactStatus) :
    (Authorization × FactStatus) × (Consequence × Target × FactStatus) :=
  let (allowed, triggered) := actionStatuses actions combine onExercise applies performed
  ((authorization, allowed), (consequence, target, triggered))

end RelationClaims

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
