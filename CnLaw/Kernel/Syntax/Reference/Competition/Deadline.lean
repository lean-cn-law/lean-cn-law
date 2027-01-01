import CnLaw.Kernel.Syntax.Reference.CompetitionConditions
import CnLaw.Kernel.Temporal.TimePeriod

/-! Generic opposition of event-anchored statutory deadlines. A known
opposite result proves only a difference between interpretations; it
does not authenticate the evidence, adopt a reading or determine liability. -/
namespace CnLaw.Syntax.NodeCompetition
open CnLaw.Organization CnLaw.TimePeriod

/-- A single observation is shared by all alternative anchor programs.
The actual source-bound reader must validate the event/actor and supply
this observation; the calendar is a supplied observation, not a default. -/
structure DeadlineObservation where
  event : Ymd
  schedule : DaySchedule
  clock : Option (Nat × Nat)

/-- Three-valued projection of the existing calendar result, shared by
computed statutory periods and independently established due dates. -/
def deadlineOutcomeStatus : TimeOutcome DeadlineStatus → FactStatus
  | .determined .timely => .established
  | .determined .expired => .negated
  | .unknown _ => .undetermined

/-- A missing or invalid anchor cannot prove lateness, just as an unknown
calendar or clock cannot prove timeliness. -/
def deadlineStatus (spec : PeriodSpec) (rule : StartRule) (policy : HolidayPolicy)
    (facts : DeadlineObservation) (anchor : Option Ymd) : FactStatus :=
  match anchor with
  | none => .undetermined
  | some start => deadlineOutcomeStatus
      (checkPeriodAt start facts.event spec rule policy facts.schedule facts.clock)

/-- A verified due date may instead be imposed by an actual source-bound
order. Its computation is not inferred from the observation date. -/
def specifiedDeadlineStatus (facts : DeadlineObservation) (start last : Option Ymd) : FactStatus :=
  match start,last with
  | some first,some final => deadlineOutcomeStatus (checkDeadline first final facts.event facts.clock)
  | _,_ => .undetermined

/-- Choice of anchor when prior knowledge of a relevant event or disposition
has independently been established. Neither option asserts such knowledge. -/
inductive PriorKnowledgeAnchor where
  | opening
  | openingNotice
  deriving DecidableEq, BEq

/-- The opening event, notice of that event, knowledge of a disposition,
and whether the latter was known before opening are different facts.
A day is not an assertion of the relation of knowledge before opening.
For equal days the independently observed before/after relation controls. -/
structure OpeningKnowledgeEvidence where
  opening : Option Ymd
  knowledgeOfOpening : Option Ymd
  knowledgeOfEvent : Option Ymd
  priorKnowledge : FactStatus

private def OpeningKnowledgeEvidence.checkedOpening (facts : OpeningKnowledgeEvidence) :
    Option Ymd := do
  let opening ← facts.opening
  guard opening.valid
  guard (!facts.knowledgeOfOpening.any (fun date => !date.valid || date.lt opening))
  guard (!facts.knowledgeOfEvent.any (fun date => !date.valid))
  return opening

/-- Select only the independently justified branch. Even a supplied opening
notice cannot replace the distinct post-opening knowledge observation.
Inconsistent or incomplete chronology is unresolved, not a late declaration. -/
def OpeningKnowledgeEvidence.anchor (facts : OpeningKnowledgeEvidence)
    (priorAnchor : PriorKnowledgeAnchor) : Option Ymd :=
  match facts.priorKnowledge with
  | .undetermined => none
  | .established => do
    let opening ← facts.checkedOpening
    guard (!facts.knowledgeOfEvent.any (fun date => opening.lt date))
    match priorAnchor with
    | .opening => some opening
    | .openingNotice => facts.knowledgeOfOpening
  | .negated => do
    let opening ← facts.checkedOpening
    let date ← facts.knowledgeOfEvent
    guard (!date.lt opening)
    return date

/-- Once prior knowledge is negated, the two readings use the same
post-opening knowledge branch, including unknown or inconsistent evidence. -/
theorem OpeningKnowledgeEvidence.negated_same_anchor (facts : OpeningKnowledgeEvidence)
    (notPrior : facts.priorKnowledge = .negated) :
    facts.anchor .opening = facts.anchor .openingNotice := by
  simp [OpeningKnowledgeEvidence.anchor,notPrior]

/-- An unresolved prior-knowledge relation never supplies either anchor. -/
theorem OpeningKnowledgeEvidence.unknown_anchor (facts : OpeningKnowledgeEvidence)
    (unknown : facts.priorKnowledge = .undetermined) (choice : PriorKnowledgeAnchor) :
    facts.anchor choice = none := by
  simp [OpeningKnowledgeEvidence.anchor,unknown]

theorem deadline_missing_anchor_unknown (spec : PeriodSpec) (rule : StartRule)
    (policy : HolidayPolicy) (facts : DeadlineObservation) (other : Option Ymd) :
    ¬ KnownOpposite (deadlineStatus spec rule policy facts none)
      (deadlineStatus spec rule policy facts other) := by
  simp [deadlineStatus,KnownOpposite]

/-- Arbitrary common period, calendar, clock, observation, and two verified
anchors. An act after the first adjusted end but strictly before the
second nominal end is a constructive opposition witness. No absolute day,
unit, jurisdiction or witness case is assumed. -/
theorem deadline_anchor_opposition
    (spec : PeriodSpec) (rule : StartRule) (facts : DeadlineObservation)
    (earlier later firstRaw firstLast secondRaw : Ymd)
    (earlierValid : earlier.valid = true)
    (eventValid : facts.event.valid = true)
    (lastValid : firstLast.valid = true)
    (earlierChronology : facts.event.lt earlier = false)
    (endChronology : firstLast.lt earlier = false)
    (first : computeRawPeriodEnd earlier spec rule facts.schedule = .determined firstRaw)
    (notBeforeRaw : facts.event.lt firstRaw = false)
    (adjusted : adjustForHoliday facts.schedule firstRaw = .determined firstLast)
    (afterFirst : firstLast.lt facts.event = true)
    (laterChronology : facts.event.lt later = false)
    (second : computeRawPeriodEnd later spec rule facts.schedule = .determined secondRaw)
    (beforeSecond : facts.event.lt secondRaw = true) :
    KnownOpposite (deadlineStatus spec rule .rolloverToNextWorkday facts (some earlier))
      (deadlineStatus spec rule .rolloverToNextWorkday facts (some later)) := by
  have a := checkPeriodAt_after_adjusted earlier facts.event firstRaw firstLast spec rule
    facts.schedule facts.clock earlierValid eventValid lastValid earlierChronology
    endChronology first notBeforeRaw adjusted afterFirst
  have b := checkPeriodAt_before_raw later facts.event secondRaw spec rule
    .rolloverToNextWorkday facts.schedule facts.clock eventValid laterChronology second beforeSecond
  simp [deadlineStatus,deadlineOutcomeStatus,KnownOpposite,a,b]

/-- Equal factual anchors cannot be a witness of competing deadlines for
the same actual legal period and the same case observations. -/
theorem same_deadline_anchor_no_competition (spec : PeriodSpec) (rule : StartRule)
    (policy : HolidayPolicy) (facts : DeadlineObservation) (anchor : Option Ymd) :
    ¬ KnownOpposite (deadlineStatus spec rule policy facts anchor)
      (deadlineStatus spec rule policy facts anchor) := by
  cases h : deadlineStatus spec rule policy facts anchor <;> simp [KnownOpposite,h]

end CnLaw.Syntax.NodeCompetition
