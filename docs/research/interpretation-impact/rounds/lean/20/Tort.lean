namespace CnLaw.Semantics.TortLiabilityBoundaries

/-- 侵权责任编中可精确区分的责任结果标签；“相应”“减轻”的程度由外部认定。 -/
inductive LiabilityOutcome where
  | noLiability
  | reducedLiability
  | ordinaryLiability
  | supplementaryLiability
  | otherLawApplies
  deriving DecidableEq, Repr

/-! ## 第1176条：自甘风险 -/

/-- 第1176条第1款：自甘风险的参加者免责条件。只有自愿参加具有一定风险的文体活动、
损害由其他参加者的行为造成，且该参加者对损害的发生没有故意或重大过失时，才对该参加者免责；
其他情形交回一般侵权规则。 -/
def selfRiskParticipantOutcome
    (voluntary risky injuryByParticipant intent grossNegligence : Bool) : LiabilityOutcome :=
  if !(voluntary && risky && injuryByParticipant) then
    .otherLawApplies
  else if intent || grossNegligence then
    .ordinaryLiability
  else
    .noLiability
end CnLaw.Semantics.TortLiabilityBoundaries
