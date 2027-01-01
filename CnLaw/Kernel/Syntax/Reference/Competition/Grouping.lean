import CnLaw.Kernel.Syntax.Tree.DeadlineEvidence
import CnLaw.Kernel.Syntax.Tree.Quantity
import CnLaw.Kernel.Syntax.Reference.CompetitionConditions
import CnLaw.Kernel.Syntax.Reference.Competition.Selected

namespace CnLaw.Syntax.Static
open CnLaw.Organization CnLaw.Objects CnLaw.TemporalValidity CnLaw.LegalModel
open CnLaw.TimePeriod
open CnLaw.Syntax.NodeCompetition
variable {E T Time : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key}

/-- A raw observation belongs to the actual occurrence, the same concrete
case subject and the same concrete matter. Assessment time is not substituted
for an earlier act. -/
structure ScopedObservationInstance (T : Type) where
  event : DatedOccurrenceKey T
  person : ObjectId
  matter : ObjectId
  deriving DecidableEq

structure CaseEventBinding (T : Type) where
  occurrence : Nat
  event : DatedOccurrenceKey T

structure CaseParticipantBinding where
  occurrence : Nat
  concrete : ObjectId

/-- Independent case evidence: actual event/participant identities are
keyed by their selected source occurrence. No source label or string
matching assigns a fact to a legal role. -/
structure ScopedGroupingContext (T : Type) where
  assessment : DatedOccurrenceKey T
  person : ObjectId
  matter : ObjectId
  events : List (CaseEventBinding T)
  participants : List CaseParticipantBinding

structure ScopedGroupingEvidence (T : Type) where
  context : ScopedGroupingContext T
  observations : Observations (ScopedObservationInstance T)
  dates : List (FactKey DeadlineOrderInstance × Ymd)
  deadlineObservation : DeadlineObservation
  observationDemands : List (FactKey (ScopedObservationInstance T))
  dateDemands : List (FactKey DeadlineOrderInstance)

private structure GroupingInputStatus where
  name : Lean.Name
  anchor : Nat
  status : FactStatus

/-- The two readings receive the same case, observation instant, original
fact record and exact checked observation demands. This is a hypothetical
comparison query, not an adopted interpretation or a judgment of a real case. -/
structure PreparedGroupingCase (group : PreparedGroupingReadings s) (T : Type) where
  private mk ::
  event : DatedOccurrenceKey T
  person : ObjectId
  observations : Observations (DatedOccurrenceKey T)
  demands : List (Lean.Name × FactKey (DatedOccurrenceKey T))
  statuses : List (Lean.Name × FactStatus)
  /-- The preceding observation/demand fields belong to the original
  single-event API; a composite case records its typed raw evidence here. -/
  scopedEvidence : Option (ScopedGroupingEvidence T) := none

/-- Freeze the selected source fold and exact input-owner roster once.
This mathematical program cannot construct a case certificate or assert
that hypothetical statuses are actual observed evidence. -/
structure PreparedGroupingProgram where
  private mk ::
  anchors : List (Lean.Name × Nat)
  formulas : List (Lean.Name × ConditionFormula)

/-- All alternatives of the same prepared source share the exact
certified coordinate result. Their formulas may disagree for the same
facts; the proof authenticates no actual fact or adopted interpretation. -/
theorem PreparedGroupingReadings.sameAlternativeCoordinates
    (group : PreparedGroupingReadings s)
    (left right : PreparedGroupingAlternative) (anchors : List (Cursor s)) :
    ((left.located group.inputs).certify anchors).map (fun c => (c.site,c.anchors)) =
      ((right.located group.inputs).certify anchors).map (fun c => (c.site,c.anchors)) :=
  LocatedConditionPlan.certifyCoordinates_sameInputs _ _ anchors rfl rfl

private def checkedGroupingProgram (group : PreparedGroupingReadings s)
    (anchors : List (Lean.Name × Nat)) : Except Failure PreparedGroupingProgram := do
  let some first := group.alternatives.head? | throw .missingEvidence
  let plan := first.located group.inputs
  let source ← plan.certify (group.inputs.map (·.owner))
  unless source.site == s.record.site && source.anchors == anchors do throw .wrongSource
  -- Every alternative has the same exact operand roster by construction.
  -- certifyCoordinates_sameInputs establishes that its formula cannot change
  -- the anchor/source authentication, so certify the shared roster once.
  let plans := group.alternatives.map fun alternative => (alternative.key,alternative.formula)
  unless plans.map (·.1) == group.roster.keys do throw .wrongSource
  return ⟨anchors,plans⟩

/-- The one original compiled source fold on an ordered exact input roster. -/
def PreparedGroupingProgram.evaluate (program : PreparedGroupingProgram)
    (values : List FactStatus) : Except Failure (List (Lean.Name × FactStatus)) := do
  unless program.anchors.length == values.length do throw .conflict
  let inputs := (program.anchors.map (·.1)).zip values
  let value := fun field => ((inputs.find? fun input => input.1 == field).map (·.2)).getD .undetermined
  return program.formulas.map fun (name,formula) => (name,formula.evaluate value)

private def evaluateGroupingInputs (group : PreparedGroupingReadings s)
    (inputs : List GroupingInputStatus) : Except Failure (List (Lean.Name × FactStatus)) := do
  let prepared ← checkedGroupingProgram group (inputs.map (fun input => (input.name,input.anchor)))
  prepared.evaluate (inputs.map (·.status))

/-- The same source program for mathematical equivalence, without the case
evidence API. The first canonical plan fixes the exact source anchor roster. -/
def PreparedGroupingReadings.mathematicalProgram (group : PreparedGroupingReadings s) :
    Except Failure PreparedGroupingProgram := do
  let some (_,first) := group.plans.head? | throw .missingEvidence
  checkedGroupingProgram group (first.inputs.map fun operand => (operand.name,operand.owner.id))


/-- Materialize the existing mathematical program from the one already
prepared grouping and its exact distinct owner roster. No case observation
or reading adoption follows from this proof. -/
theorem PreparedGroupingReadings.mathematicalProgram_fromOwners
    (group : PreparedGroupingReadings s)
    (nonempty : group.alternatives ≠ [])
    (distinct : (group.inputs.map fun input => input.owner.id).Nodup)
    (keys : group.alternatives.map (·.key) = group.roster.keys) :
    ∃ program, group.mathematicalProgram = .ok program ∧
      program.anchors = group.inputs.map (fun input => (input.name,input.owner.id)) ∧
      program.formulas = group.alternatives.map (fun alternative => (alternative.key,alternative.formula)) := by
  cases found : group.alternatives with
  | nil => exact False.elim (nonempty found)
  | cons first rest =>
    obtain ⟨certificate,certified,site,anchors⟩ :=
      (first.located group.inputs).certify_owners rfl distinct
    let program : PreparedGroupingProgram :=
      ⟨group.inputs.map (fun input => (input.name,input.owner.id)),
        group.alternatives.map (fun alternative => (alternative.key,alternative.formula))⟩
    refine ⟨program,?_,rfl,by simp [program,found]⟩
    have actualKeys : ((first :: rest).map fun alternative =>
        (alternative.key,alternative.formula)).map Prod.fst = group.roster.keys := by
      simpa only [List.map_map,Function.comp_def,← found] using keys
    have firstInputs : (first.located group.inputs).inputs = group.inputs := rfl
    rw [firstInputs] at certified anchors
    simp only [List.map_cons,List.map_map,Function.comp_def] at actualKeys
    simp [PreparedGroupingReadings.mathematicalProgram,PreparedGroupingReadings.plans,
      firstInputs,checkedGroupingProgram, found,certified,site,anchors,
      Function.comp_def,actualKeys,program,bind,Except.bind] <;> rfl
/-- Same existing evidence and source certificate readers for every
alternative. A changed input, owner, event or role cannot be hidden by
an identical candidate name. Structural errors remain errors. -/
def PreparedGroupingReadings.prepareCase [DecidableEq E] [DecidableEq T]
    (group : PreparedGroupingReadings s) (event : DatedOccurrenceKey T) (person : ObjectId)
    (facts : Observations (DatedOccurrenceKey T)) :
    Except Failure (PreparedGroupingCase group T) := do
  let some (_,first) := group.plans.head? | throw .missingEvidence
  let some root := Cursor.at? s group.governingScope | throw .invalidTree
  let demands ← first.conditionDemands root event person
  -- Preserve the checked one-event binding, then use the identical indexed
  -- source statuses for every competing fold.
  let _ ← demands.sourcePlan.bind demands.demands
  let inputs := demands.demands.map fun (name,fact) =>
    (⟨name,fact.occurrence,fact.readCondition facts⟩ : GroupingInputStatus)
  let statuses ← evaluateGroupingInputs group inputs
  return ⟨event,person,facts,demands.demands,statuses,none⟩

private structure ScopedInputRead where
  input : GroupingInputStatus
  eventSources : List Nat := []
  participantSources : List Nat := []
  observations : List (FactKey (ScopedObservationInstance Ymd)) := []
  dates : List (FactKey DeadlineOrderInstance) := []

private def ScopedGroupingContext.eventAt (context : ScopedGroupingContext Ymd) (occurrence : Nat) :
    Option (DatedOccurrenceKey Ymd) :=
  (context.events.find? (·.occurrence == occurrence)).map (·.event)

private def ScopedGroupingContext.participantAt (context : ScopedGroupingContext Ymd) (occurrence : Nat) :
    Option ObjectId :=
  (context.participants.find? (·.occurrence == occurrence)).map (·.concrete)

private def ScopedGroupingContext.instanceFor (context : ScopedGroupingContext Ymd)
    (event : DatedOccurrenceKey Ymd) : ScopedObservationInstance Ymd :=
  ⟨event,context.person,context.matter⟩

private def FactKey.conditionEventSource (key : FactKey T) : Nat :=
  match key.role with
  | .qualifiedCondition _ predicate .. => predicate.occurrence
  | .actorParticipation _ evidence => evidence.predicate.occurrence
  | .adjunctObservation predicate _ => predicate.predicate.occurrence
  | .nominalPredicateCondition _ _ _ clause _ => clause.predicate.occurrence
  | _ => key.occurrence

private def readScopedInput [DecidableEq E] (located : LocatedConditionPlan s)
    (root : Cursor s) (operand : ConditionInput s) (context : ScopedGroupingContext Ymd)
    (facts : Observations (ScopedObservationInstance Ymd))
    (observation : DeadlineObservation) (dates : List (FactKey DeadlineOrderInstance × Ymd)) :
    Except Failure ScopedInputRead := do
  let result := fun status => (⟨operand.name,operand.owner.id,status⟩ : GroupingInputStatus)
  let grammar := operand.binding.node.row.grammar
  -- Legal expiry is derived only from an independently observed actual due
  -- date, never an arbitrary Boolean keyed by the word "overdue".
  if let some (.expiredFrom _) := grammar.details.deadlineSource then
    let expiry ← operand.binding.expiredDeadline
    let source := expiry.source.governor.id
    let some event := context.eventAt source |
      return {input := result .undetermined,eventSources := [source]}
    let order : DeadlineOrderInstance := ⟨event,context.person,context.matter⟩
    let key ← expiry.dateKey order
    return {
      input := result (← expiry.overdueStatus order observation dates)
      eventSources := [source]
      dates := [key] }
  -- A marked governing verb with an actual open complement retains its
  -- exact independently observed commanded contents and thematic issuer.
  if operand.owner.node.row.grammar.category == .lex .VERB &&
      (operand.owner.children.getD []).any (fun child => child.node.row.grammar.dependency == some .xcomp) then
    let frame ← operand.owner.owningPredicateContent
    unless frame.predicate.id == operand.binding.id do throw .wrongSource
    let source ← frame.clausalGovernanceSource .xcomp
    let actual := source.governor.occurrence
    let participant := source.participant.occurrence
    let info := fun status => ({
      input := result status
      eventSources := [actual]
      participantSources := [participant] } : ScopedInputRead)
    let some event := context.eventAt actual | return info .undetermined
    let some issuer := context.participantAt participant | return info .undetermined
    let keys := source.demands (context.instanceFor event) issuer context.person
    let prepared := info (FactStatus.all (keys.map (·.read facts)))
    return {prepared with observations := keys}
  -- All other operands use the existing typed source condition reader.
  let prototype ← located.ordinaryDemand root operand context.assessment context.person
  unless prototype.site == s.record.site && prototype.occurrence == operand.owner.id do throw .wrongSource
  let source := prototype.conditionEventSource
  let some event := context.eventAt source |
    return {input := result .undetermined,eventSources := [source]}
  let key : FactKey (ScopedObservationInstance Ymd) :=
    ⟨prototype.site,prototype.occurrence,context.instanceFor event,prototype.role⟩
  return {input := result (key.readCondition facts),eventSources := [source],observations := [key]}

/-- A source-derived composite case. One dated assessment may concern
earlier distinct acts at the same source. Their actual event and participant
bindings are validated against this exact input roster. An extra binding,
duplicate binding or future event is a structural failure; absent facts
remain unknown. This prepares hypotheses, not a real legal judgment. -/
def PreparedGroupingReadings.prepareScopedCase [DecidableEq E]
    (group : PreparedGroupingReadings s) (context : ScopedGroupingContext Ymd)
    (facts : Observations (ScopedObservationInstance Ymd))
    (observation : DeadlineObservation) (dates : List (FactKey DeadlineOrderInstance × Ymd)) :
    Except Failure (PreparedGroupingCase group Ymd) := do
  let occurrences := context.assessment :: context.events.map (·.event)
  unless occurrences.all (fun a => occurrences.all (fun b =>
      a.event != b.event || a.instant == b.instant)) &&
      observation.event == context.assessment.instant && observation.event.valid &&
      (context.events.map (·.occurrence)).Nodup &&
      (context.participants.map (·.occurrence)).Nodup &&
      context.events.all (fun row => row.event.instant.valid && !observation.event.lt row.event.instant) do
    throw .wrongSource
  let some (_,first) := group.plans.head? | throw .missingEvidence
  let some root := Cursor.at? s group.governingScope | throw .invalidTree
  let inputs ← first.inputs.mapM fun operand => readScopedInput first root operand context facts observation dates
  let eventSources := inputs.flatMap (·.eventSources)
  let participantSources := inputs.flatMap (·.participantSources)
  unless context.events.all (fun row => eventSources.contains row.occurrence) &&
      context.participants.all (fun row => participantSources.contains row.occurrence) do throw .wrongSource
  let observations : List (FactKey (ScopedObservationInstance Ymd)) := inputs.flatMap (·.observations)
  unless observations.Nodup do throw .conflict
  let statuses ← evaluateGroupingInputs group (inputs.map (·.input))
  return ⟨context.assessment,context.person,[],[],statuses,some {
    context := context
    observations := facts
    dates := dates
    deadlineObservation := observation
    observationDemands := observations
    dateDemands := (inputs.flatMap (·.dates)).eraseDups }⟩

/-- Pure mathematical projection of an already prepared source program.
An exact roster of abstract statuses is not an observed case and cannot
construct PreparedGroupingCase or a competition certificate. It exists for
legacy mathematical equivalence theorems, not for legal case judgments. -/
def PreparedGroupingReadings.abstractStatuses (group : PreparedGroupingReadings s)
    (values : List FactStatus) : Except Failure (List (Lean.Name × FactStatus)) := do
  (← group.mathematicalProgram).evaluate values

/-- A bounded quantitative result of the actual same conditional source.
A quantitative phrase somewhere in the sentence is not enough: both
the complete condition roster and the chosen result predicate must
belong to the one explicitly marked governing body. -/
structure GroupingQuantityConclusion (group : PreparedGroupingReadings s) where
  private mk ::
  predicate : SourcePredicateOccurrence
  operator : Nat
  modality : NKind
  band : BoundedQuantity s

def PreparedGroupingReadings.quantityConclusion [DecidableEq E]
    (group : PreparedGroupingReadings s) (verb : Cursor s) :
    Except Failure (GroupingQuantityConclusion group) := do
  let some root := Cursor.at? s group.governingScope | throw .invalidTree
  let result ← root.conditionalResult verb
  let condition := result.scope.condition
  unless condition.node.start ≤ group.anchor && group.anchor ≤ condition.id &&
      group.plans.all (fun (_,plan) => plan.inputs.all (fun operand =>
        condition.node.start ≤ operand.owner.node.start && operand.owner.id ≤ condition.id))
    do throw .wrongSource
  let frame := result.content
  let some operator := frame.modal | throw .missingEvidence
  unless operator.normativeOperator do throw .wrongSource
  let some kind := operator.modality | throw .missingEvidence
  let some obj := frame.object | throw .missingField
  return ⟨← frame.predicate.predicateOccurrence,operator.id,kind,← obj.boundedQuantity⟩

/-- Exact source components assemble the original quantitative
conclusion without re-reducing the selected registry. In particular,
the actual conditional result, complete condition-operand containment,
actual modal operator and actual bounded object remain required.
A structural magnitude or a hypothetical formula alone cannot supply
any of these premises. -/
theorem PreparedGroupingReadings.quantityConclusion_fromComponents [DecidableEq E]
    (group : PreparedGroupingReadings s) (root verb : Cursor s)
    (result : ConditionalResult s)
    (rootExact : Cursor.at? s group.governingScope = some root)
    (conditional : root.conditionalResult verb = .ok result)
    (anchorLower : result.scope.condition.node.start ≤ group.anchor)
    (anchorUpper : group.anchor ≤ result.scope.condition.id)
    (operands : group.plans.all (fun (_,plan) => plan.inputs.all (fun operand =>
      result.scope.condition.node.start ≤ operand.owner.node.start &&
        operand.owner.id ≤ result.scope.condition.id)) = true)
    (operator : Cursor s) (kind : NKind) (object : Cursor s)
    (predicate : SourcePredicateOccurrence) (band : BoundedQuantity s)
    (modal : result.content.modal = some operator)
    (normative : operator.normativeOperator = true)
    (modality : operator.modality = some kind)
    (actualObject : result.content.object = some object)
    (actualPredicate : result.content.predicate.predicateOccurrence = .ok predicate)
    (actualBand : object.boundedQuantity = .ok band) :
    ∃ conclusion, group.quantityConclusion verb = .ok conclusion ∧
      conclusion.predicate = predicate ∧ conclusion.operator = operator.id ∧
      conclusion.modality = kind ∧ conclusion.band = band := by
  refine ⟨⟨predicate,operator.id,kind,band⟩,?_,rfl,rfl,rfl,rfl⟩
  simp [PreparedGroupingReadings.quantityConclusion,rootExact,conditional,
    anchorLower,anchorUpper,operands,modal,normative,modality,actualObject,
    actualPredicate,actualBand,bind,Except.bind] <;> rfl

/-- The same registered source and exact observation boundary apply to both
hypotheses. Their unverified status is not changed by an opposition proof. -/
def PreparedGroupingCase.applicable [DecidableEq E] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)] [clock : BoundaryClock Time]
    [DecidableEq T] {group : PreparedGroupingReadings s}
    (facts : PreparedGroupingCase group T) (windows : Edition.WindowIndex E Time)
    (observationClock : EditionClock T) (instant : T) : Bool :=
  facts.event.instant == instant &&
    group.roster.window.statusAt? observationClock instant == some .inForce &&
    (match observationClock.boundaryAt? clock.basis instant with
    | none => false
    | some point => point.legalDay == observationClock.legalDay instant &&
        decide (windows.selectionAtObservation point = .unique s.edition s.ref)) &&
    (db.exactSource (.unique s.edition s.ref) s.record.site.source).isOk

/-- Evaluate the proposed quantity under one source-bound hypothesis.
The bound is the same actual result for every alternative. This does not
adopt an unverified interpretation or convert a missing sample into zero. -/
def GroupingQuantityConclusion.assess [DecidableEq E] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)] [BoundaryClock Time]
    {group : PreparedGroupingReadings s} (conclusion : GroupingQuantityConclusion group)
    (facts : PreparedGroupingCase group Ymd) (windows : Edition.WindowIndex E Time)
    (clock : EditionClock Ymd) (alternative : Lean.Name)
    (samples : List (FactKey (ScopedObservationInstance Ymd) × ScaledMagnitude)) :
    Except Failure FactStatus := do
  unless group.roster.keys.contains alternative do throw .wrongSource
  let some scopedFacts := facts.scopedEvidence | throw .missingEvidence
  unless facts.applicable windows clock facts.event.instant do return .undetermined
  let instanceId := scopedFacts.context.instanceFor facts.event
  let quantity := conclusion.band.assess instanceId facts.person samples
  return quantity.and ((facts.statuses.lookup alternative).getD .undetermined)

/-- Canonical candidates are generated only from the actual prepared
declaration and its source-bound scope. Unknown status cannot prove either
known Boolean answer. -/
def PreparedGroupingReadings.candidates [DecidableEq E] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)] [BoundaryClock Time] [DecidableEq T]
    (group : PreparedGroupingReadings s) (windows : Edition.WindowIndex E Time)
    (clock : EditionClock T) : Array (Candidate (PreparedGroupingCase group T) T Bool) :=
  statusRosterCandidates group.roster.keys (fun facts instant => facts.applicable windows clock instant)
    (fun facts key => (facts.statuses.lookup key).getD .undetermined)

theorem PreparedGroupingReadings.candidates_keys [DecidableEq E] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)] [BoundaryClock Time] [DecidableEq T]
    (group : PreparedGroupingReadings s) (windows : Edition.WindowIndex E Time)
    (clock : EditionClock T) :
    ((group.candidates windows clock).map (·.key)).toList = group.roster.keys :=
  statusRosterCandidates_keys _ _ _

/-- The existing generic certificate interface is reused directly; these
indices and judgments are constrained by the exact canonical candidate
array, not by user-supplied functions. -/
abbrev GroupingCertificate [DecidableEq E] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)] [BoundaryClock Time] [DecidableEq T]
    (group : PreparedGroupingReadings s) (windows : Edition.WindowIndex E Time)
    (clock : EditionClock T) :=
  Certificate (group.candidates windows clock)

section AutomaticCertificates
variable [DecidableEq E] [LT Time] [DecidableRel ((· < ·) : Time → Time → Prop)]
  [BoundaryClock Time] [DecidableEq T]
  (group : PreparedGroupingReadings s) (windows : Edition.WindowIndex E Time)
  (clock : EditionClock T)

/-- The actual computed, source-bound statuses produce Lean proofs for
known answers only. No supplied candidate function, equality claim,
numbered pair, or manually authored proof enters this path. -/
def PreparedGroupingReadings.certifyCase (facts : PreparedGroupingCase group T)
    (instant : T) : CertifiedCase (group.candidates windows clock) := by
  unfold PreparedGroupingReadings.candidates
  exact certifyStatusRosterCase (F := PreparedGroupingCase group T) (T := T) group.roster.keys
    (fun row t => row.applicable windows clock t)
    (fun row key => (row.statuses.lookup key).getD .undetermined) facts instant

/-- Actual same-case, same-instant proofs and the existing all-pairs
certificate search. The admissible case domain comes from independent
evidence; lack of an opposition sample never proves global agreement. -/
def PreparedGroupingReadings.certificates
    (samples : List (PreparedGroupingCase group T × T)) :
    Array (GroupingCertificate group windows clock) :=
  searchCertifiedCases (samples.map fun sample => group.certifyCase windows clock sample.1 sample.2)

/-- Coverage is a proved property of this exact canonical roster, using the
existing generic completeness theorem. No per-law proof function. -/
theorem PreparedGroupingReadings.certificates_complete
    (samples : List (PreparedGroupingCase group T × T))
    (checked : projectedCaseCoverage group.roster.keys.length
      ((samples.map fun sample => group.certifyCase windows clock sample.1 sample.2).map
        CertifiedCase.indexAnswers) = true) :
    ∀ i j : Fin (group.candidates windows clock).size, i < j →
      (i.val,j.val) ∈ (coverage (group.candidates windows clock)
        (group.certificates windows clock samples)).certified.toList := by
  have size : (group.candidates windows clock).size = group.roster.keys.length := by
    simpa using congrArg List.length (group.candidates_keys windows clock)
  exact searchCertifiedCases_complete _ _ size checked

/-- Enumerate a bounded complete finite three-valued domain of the actual
observation keys. The caller's independent admissibility test controls
which hypothetical combinations are permitted. The budget rejects the
entire enumeration if incomplete, rather than dropping negative controls. -/
private def groupingAssignments :
    List (Lean.Name × FactKey (DatedOccurrenceKey T)) → List (Observations (DatedOccurrenceKey T))
  | [] => [[]]
  | (_,key) :: rest => [FactStatus.established,.negated,.undetermined].flatMap fun status =>
      (groupingAssignments rest).map fun others => (key,status) :: others

/-- Genuine finite proof search supplied with independently admissible
hypothetical observations. The keys are generated from the source reader,
not from an author-provided premise list. No asserted real case facts. -/
def PreparedGroupingReadings.hypotheticalCases (event : DatedOccurrenceKey T)
    (person : ObjectId) (maximumCases : Nat)
    (admitted : Observations (DatedOccurrenceKey T) → Bool) :
    Except Failure (List (PreparedGroupingCase group T × T)) := do
  let baseline ← group.prepareCase event person []
  unless 3 ^ baseline.demands.length ≤ maximumCases do throw .missingEvidence
  ((groupingAssignments baseline.demands).filter admitted).mapM fun observations => do
    return (← group.prepareCase event person observations,event.instant)

end AutomaticCertificates

end CnLaw.Syntax.Static
