namespace CnLaw.Semantics.TortLiabilityBoundaries
/-- 第1176条第2款：活动组织者的责任不因参加者之间的自甘风险免责而当然免除，
而应另依第1198—1201条判断。 -/
inductive OrganizerRoute where
  | applySafetyProvisions
  | notOrganizer
  deriving DecidableEq, Repr

def organizerRoute (organizer : Bool) : OrganizerRoute :=
  if organizer then .applySafetyProvisions else .notOrganizer
/-! ## 第1198条：安全保障义务 -/

/-- 第1198条：区分直接责任、第三人原因下的补充责任与不承担本条责任。
`covered` 表示场所/活动属于本条覆盖范围，`operatorRole` 表示被告是经营者、管理者
或群众性活动组织者，`failedSafetyDuty` 表示未尽安全保障义务，`harm` 表示造成他人
损害，`thirdPartyCaused` 表示损害由第三人行为造成。 -/
def safetyObligationOutcome
    (covered operatorRole failedSafetyDuty harm thirdPartyCaused : Bool) : LiabilityOutcome :=
  if !(covered && operatorRole && harm) then
    .otherLawApplies
  else if thirdPartyCaused then
    if failedSafetyDuty then .supplementaryLiability else .noLiability
  else if failedSafetyDuty then
    .ordinaryLiability
  else
    .noLiability
/-- 补充责任承担后可以向第三人追偿；其他责任结果不适用本条的追偿规则。 -/
def recourseAgainstThirdParty (outcome : LiabilityOutcome) : Bool :=
  outcome == .supplementaryLiability
end CnLaw.Semantics.TortLiabilityBoundaries
