import Lean
import CnLaw.Kernel.Syntax.Tree.DeadlineEvidence
import CnLaw.Kernel.Syntax.Artifact.Codec

/-! The selected period's conditional anchor-separation theorem. This
proves an implication, not existence of an admissible case witness. -/
namespace CnLawNormVerify.ReviewDeadlineLogic
open Lean CnLaw CnLaw.Syntax.Static CnLaw.Syntax.NodeCompetition CnLaw.Organization CnLaw.TimePeriod

private def AnchorCondition (spec : PeriodSpec) (rule : StartRule)
    (left right : PriorKnowledgeAnchor) : Prop :=
  ∀ (knowledge : OpeningKnowledgeEvidence) (facts : DeadlineObservation)
    (earlier later firstRaw firstLast secondRaw : Ymd),
    knowledge.priorKnowledge = .established →
    knowledge.anchor left = some earlier →
    knowledge.anchor right = some later →
    earlier.valid = true → facts.event.valid = true → firstLast.valid = true →
    facts.event.lt earlier = false → firstLast.lt earlier = false →
    computeRawPeriodEnd earlier spec rule facts.schedule = .determined firstRaw →
    facts.event.lt firstRaw = false →
    adjustForHoliday facts.schedule firstRaw = .determined firstLast →
    firstLast.lt facts.event = true → facts.event.lt later = false →
    computeRawPeriodEnd later spec rule facts.schedule = .determined secondRaw →
    facts.event.lt secondRaw = true →
    KnownOpposite (deadlineStatus spec rule .rolloverToNextWorkday facts (knowledge.anchor left))
      (deadlineStatus spec rule .rolloverToNextWorkday facts (knowledge.anchor right))

private theorem anchorCondition_sound (spec : PeriodSpec) (rule : StartRule)
    (left right : PriorKnowledgeAnchor) : AnchorCondition spec rule left right := by
  intro knowledge facts earlier later firstRaw firstLast secondRaw _prior l r
    earlierValid eventValid lastValid earlierChronology endChronology first
    notBeforeRaw adjusted afterFirst laterChronology second beforeSecond
  rw [l,r]
  exact deadline_anchor_opposition spec rule facts earlier later firstRaw firstLast secondRaw
    earlierValid eventValid lastValid earlierChronology endChronology first notBeforeRaw adjusted
    afterFirst laterChronology second beforeSecond

private structure ConditionalPair (roster : DeadlineReadings) (spec : PeriodSpec) (policy : DeadlinePeriodPolicy) where
  left : Fin roster.alternatives.length
  right : Fin roster.alternatives.length
  leftOpening : (roster.alternatives[left.val]'left.isLt).program.program.priorAnchor = .opening
  rightNotice : (roster.alternatives[right.val]'right.isLt).program.program.priorAnchor = .openingNotice
  proven : AnchorCondition spec policy.startRule
    (roster.alternatives[left.val]'left.isLt).program.program.priorAnchor
    (roster.alternatives[right.val]'right.isLt).program.program.priorAnchor

private def output {roster : DeadlineReadings} {spec : PeriodSpec} {policy : DeadlinePeriodPolicy}
    (p : ConditionalPair roster spec policy) : Json :=
  Json.mkObj [("leftIndex",toJson p.left.val),("rightIndex",toJson p.right.val)]

/-- Only the selected actual source geometry and common declared policy.
Documentary pins are NOT authenticated here. No dates, calendar, knowledge,
actor, estate, or applicability facts are supplied by this adapter. -/
def project [DecidableEq E] {db : Registry E} {key : ProvisionId} {s : Selected db key}
    (scope : Cursor s) (roster : DeadlineReadings) : Except Failure (Option Json) := do
  scope.authenticateReadingDeclaration (.eventDeadline roster)
  let geometry ← scope.deadlinePeriodSource
  let spec ← geometry.periodSpec
  let some policy := roster.context | return none
  unless policy.holidayPolicy == .rolloverToNextWorkday do return none
  let mut pairs := #[]
  for left in List.finRange roster.alternatives.length do
    for right in List.finRange roster.alternatives.length do
      if l : (roster.alternatives[left.val]'left.isLt).program.program.priorAnchor = .opening then
        if r : (roster.alternatives[right.val]'right.isLt).program.program.priorAnchor = .openingNotice then
          let proof : ConditionalPair roster spec policy :=
            ⟨left,right,l,r,anchorCondition_sound _ _ _ _⟩
          pairs := pairs.push (output proof)
  if pairs.size != 1 then return none
  return some (Json.mkObj [("theorem",toJson "deadline-anchor-opposition"),("pairs",toJson pairs),
    ("measure",Json.mkObj [("numberNodeId",toJson geometry.measure.number.id),
      ("unitNodeId",toJson geometry.measure.unit.id),("amount",toJson geometry.measure.amount),
      ("scale",toJson geometry.measure.scale)]),("knowledgeNodeId",toJson geometry.knowledge.id),
    ("governingNodeId",toJson geometry.predicate.id),("holderNodeId",toJson geometry.holder.id)])

end CnLawNormVerify.ReviewDeadlineLogic
