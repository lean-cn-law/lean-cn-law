import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Reference.Competition.Deadline
import CnLaw.Kernel.Syntax.Tree.Quantity

namespace CnLaw.Syntax.Static
open CnLaw.Objects CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Syntax.NodeCompetition
variable {E : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key}

/-- An actual deadline belongs to a concrete order, recipient and matter,
not a later observation. Several later observations can read the same
deadline; another order on the same day cannot. These identifiers are
supplied as case evidence, not inferred from statutory class words. -/
structure DeadlineOrderInstance where
  order : DatedOccurrenceKey Ymd
  recipient : ObjectId
  matter : ObjectId
  deriving DecidableEq

/-- Reuse the same fact identity and unique typed observation reader for
an actual ascertained due date, with source role independent of Boolean
performance observations. -/
def ExpiredDeadline.dateKey [DecidableEq E] (p : ExpiredDeadline s)
    (order : DeadlineOrderInstance) : Except Failure (FactKey DeadlineOrderInstance) := do
  let selected ← db.exactSource (.unique s.edition s.ref) s.record.site.source
  unless selected == s.record.site do throw .wrongSource
  let governor ← p.source.governor.predicateOccurrence
  return ⟨selected,p.source.marker.id,order,.specifiedDeadlineDate governor p.source.content.id⟩

/-- Evaluate factual expiry from one externally established due date and
an independently supplied observation time. The existing calendar checker
handles chronology and closing time. This neither certifies that the
order was lawful nor adopts a competing interpretation. -/
def ExpiredDeadline.overdueStatus [DecidableEq E] (p : ExpiredDeadline s)
    (order : DeadlineOrderInstance) (observation : DeadlineObservation)
    (dates : List (FactKey DeadlineOrderInstance × Ymd)) : Except Failure FactStatus := do
  let due ← p.dateKey order
  return (specifiedDeadlineStatus observation (some order.order.instant) (observed dates due)).not

theorem ExpiredDeadline.overdue_missing [DecidableEq E] (p : ExpiredDeadline s)
    (order : DeadlineOrderInstance) (observation : DeadlineObservation)
    (due : FactKey DeadlineOrderInstance) (selected : p.dateKey order = .ok due)
    (dates : List (FactKey DeadlineOrderInstance × Ymd))
    (missing : observed dates due = none) :
    p.overdueStatus order observation dates = .ok .undetermined := by
  simp only [ExpiredDeadline.overdueStatus,selected]
  change Except.ok ((specifiedDeadlineStatus observation (some order.order.instant)
    (observed dates due)).not) = Except.ok FactStatus.undetermined
  rw [missing]
  rfl

end CnLaw.Syntax.Static

namespace CnLaw.Syntax.Static
open CnLaw.Organization CnLaw.Objects CnLaw.TimePeriod CnLaw.TemporalValidity
open CnLaw.Syntax.NodeCompetition
variable {E : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key}

/-- Exact document excerpts are independently supplied and compared once.
A matching record is supporting evidence for a hypothesis, not a proof of
competent authority or a current rule. -/
def DocumentaryPin.presentIn (pin : DocumentaryPin) (documents : List DocumentaryPin) : Bool :=
  (Ymd.ofDay? pin.published).isSome &&
    (match documents.filter (fun doc => doc.url == pin.url && doc.published == pin.published) with
    | [actual] => actual == pin
    | _ => false)

/-- Only the actual selected source and actual documentary roster can
construct a period-reading programme. No caller-supplied candidate. -/
structure PreparedDeadlineReadings (s : Selected db key) where
  private mk ::
  roster : DeadlineReadings
  scope : Nat
  knowledge : Nat
  governor : SourcePredicateOccurrence
  holder : SourceObjectOccurrence ObjectRef
  duration : PeriodSpec

/-- Shared conversion of the actual source-bound measurement, without
documentary, case, or calendar evidence. -/
def DeadlinePeriodSource.periodSpec (geometry : DeadlinePeriodSource s) : Except Failure PeriodSpec :=
  let measured := geometry.measure
  match measured.scale with
  | .calendarDay => pure (.days measured.amount)
  | .workingDay => pure (.workingDays measured.amount)
  | .calendarMonth => pure (.months measured.amount)
  | .calendarYear => pure (.years measured.amount)
  | _ => throw .wrongSource

/-- An upper-bound period on an actual governing predicate. The existing
adposition, nominal quantity and embedded-predicate readers check the
legal measure, temporal connector and actor; no lexical spelling is used.
No unexplained extra argument may be discarded by this closed shape. -/
def Cursor.declaredDeadline [DecidableEq E] (scope : Cursor s)
    (documents : List DocumentaryPin) : Except Failure (PreparedDeadlineReadings s) := do
  let (anchor,declaration) ← scope.selectedReadingDeclaration
  unless anchor.id == scope.id do throw .wrongSource
  let .eventDeadline roster := declaration | throw .wrongSource
  scope.authenticateReadingDeclaration declaration
  let some policy := roster.context | throw .missingEvidence
  unless policy.basis.presentIn documents &&
      roster.alternatives.all (fun alt => alt.program.program.support.presentIn documents) do
    throw .missingEvidence
  let geometry ← scope.deadlinePeriodSource
  let spec ← geometry.periodSpec
  let governor ← geometry.predicate.predicateOccurrence
  return ⟨roster,scope.id,geometry.knowledge.id,governor,⟨geometry.holder.id,geometry.holderRef⟩,spec⟩

/-- Concrete actor, matter and occurrence are separate from the statutory
subject class. The declaration's factual date is not the date on which a
later published interpretation is examined. -/
structure DeadlineCaseInstance where
  event : DatedOccurrenceKey Ymd
  person : ObjectId
  matter : ObjectId
  deriving DecidableEq

def PreparedDeadlineReadings.knowledgeKey (group : PreparedDeadlineReadings s)
    (instanceId : DeadlineCaseInstance) (role : DeadlineKnowledgeRole) :
    FactKey DeadlineCaseInstance :=
  ⟨s.record.site,group.knowledge,instanceId,.deadlineKnowledge group.governor group.holder role⟩

structure PreparedDeadlineCase (group : PreparedDeadlineReadings s) where
  private mk ::
  instanceId : DeadlineCaseInstance
  observation : DeadlineObservation
  knowledge : OpeningKnowledgeEvidence
  holderEligible : FactStatus
  statuses : List (Lean.Name × FactStatus)

/-- A distinct key is generated for each date and for the independently
observed prior-knowledge relation. Missing/duplicate keys remain unknown. -/
def PreparedDeadlineReadings.prepareCase (group : PreparedDeadlineReadings s)
    (instanceId : DeadlineCaseInstance) (observation : DeadlineObservation)
    (dates : List (FactKey DeadlineCaseInstance × Ymd))
    (relations : Observations DeadlineCaseInstance) : Except Failure (PreparedDeadlineCase group) := do
  unless instanceId.event.instant == observation.event do throw .wrongSource
  let facts : OpeningKnowledgeEvidence :=
    ⟨observed dates (group.knowledgeKey instanceId .opening),
     observed dates (group.knowledgeKey instanceId .openingNotice),
     observed dates (group.knowledgeKey instanceId .eventKnowledge),
     (group.knowledgeKey instanceId .priorKnowledge).read relations⟩
  let some policy := group.roster.context | throw .missingEvidence
  let statuses := group.roster.alternatives.map fun alternative =>
    let program := alternative.program.program
    (alternative.key,deadlineStatus group.duration policy.startRule
      policy.holidayPolicy observation (facts.anchor program.priorAnchor))
  let holderEligible := (group.knowledgeKey instanceId .holderEligibility).read relations
  return ⟨instanceId,observation,facts,holderEligible,statuses⟩

/-- A later lexical expiry reference can only read the very same selected
period at the same observation. This is factual expiry, not absence of
declaration or the legal consequence of silence. -/
def PreparedDeadlineCase.expiryStatuses [DecidableEq E] {group : PreparedDeadlineReadings s}
    (facts : PreparedDeadlineCase group) (marker : Cursor s) :
    Except Failure (List (Lean.Name × FactStatus)) := do
  let source ← marker.expiredPeriodSource
  unless source.scope.id == group.scope && source.knowledge.id == group.knowledge &&
      source.holder.id == group.holder.occurrence && source.holderRef == group.holder.identity do
    throw .wrongSource
  return facts.statuses.map fun (name,status) =>
    (name,if facts.holderEligible == .established then status.not else .undetermined)

/-- The statutory source is selected at the actual event day. The distinct
comparison day must be at or after that day and the actual publication of
each documentary hypothesis. This is not a finding that a draft took effect. -/
def PreparedDeadlineCase.applicable [DecidableEq E] {group : PreparedDeadlineReadings s}
    (facts : PreparedDeadlineCase group) (windows : Edition.WindowIndex E Day) (asOf : Day) : Bool :=
  let day := facts.instanceId.event.instant.toDay
  facts.holderEligible == .established && (Ymd.ofDay? asOf).isSome &&
    facts.instanceId.event.instant.valid &&
    decide (day ≤ asOf) && group.roster.window.statusAt? dateClock day == some .inForce &&
    decide (windows.selectionAtObservation (.date day) = .unique s.edition s.ref) &&
    (db.exactSource (.unique s.edition s.ref) s.record.site.source).isOk &&
    group.roster.context.any (fun policy => decide (policy.basis.published ≤ asOf)) &&
    group.roster.alternatives.all (fun alt => decide (alt.program.program.support.published ≤ asOf))

def PreparedDeadlineReadings.candidates [DecidableEq E] (group : PreparedDeadlineReadings s)
    (windows : Edition.WindowIndex E Day) : Array (Candidate (PreparedDeadlineCase group) Day Bool) :=
  statusRosterCandidates group.roster.keys (fun facts instant => facts.applicable windows instant)
    (fun facts name => (facts.statuses.lookup name).getD .undetermined)

def PreparedDeadlineReadings.certifyCase [DecidableEq E] (group : PreparedDeadlineReadings s)
    (windows : Edition.WindowIndex E Day) (facts : PreparedDeadlineCase group) (asOf : Day) :
    CertifiedCase (group.candidates windows) := by
  unfold PreparedDeadlineReadings.candidates
  exact certifyStatusRosterCase (F := PreparedDeadlineCase group) (T := Day) group.roster.keys
    (fun row instant => row.applicable windows instant)
    (fun row name => (row.statuses.lookup name).getD .undetermined) facts asOf

def PreparedDeadlineReadings.certificates [DecidableEq E] (group : PreparedDeadlineReadings s)
    (windows : Edition.WindowIndex E Day) (samples : List (PreparedDeadlineCase group × Day)) :
    Array (Certificate (group.candidates windows)) :=
  searchCertifiedCases (samples.map fun sample => group.certifyCase windows sample.1 sample.2)

end CnLaw.Syntax.Static
