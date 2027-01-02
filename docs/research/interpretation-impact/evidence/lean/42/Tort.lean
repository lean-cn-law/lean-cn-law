namespace CnLaw.Semantics.TortLiabilityBoundaries
inductive LiabilityOutcome where
  | noLiability
  | reducedLiability
  | ordinaryLiability
  | supplementaryLiability
  | otherLawApplies
  deriving DecidableEq, Repr
def selfRiskParticipantOutcome
    (voluntary risky injuryByParticipant intent grossNegligence : Bool) : LiabilityOutcome :=
  if !(voluntary && risky && injuryByParticipant) then
    .otherLawApplies
  else if intent || grossNegligence then
    .ordinaryLiability
  else
    .noLiability
inductive OrganizerRoute where
  | applySafetyProvisions
  | notOrganizer
  deriving DecidableEq, Repr
def organizerRoute (organizer : Bool) : OrganizerRoute :=
  if organizer then .applySafetyProvisions else .notOrganizer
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
def goodSamaritanRideOutcome
    (nonCommercial trafficAccident freeRide vehicleSideLiable intent grossNegligence : Bool) :
    LiabilityOutcome :=
  if !(nonCommercial && trafficAccident && freeRide && vehicleSideLiable) then
    .otherLawApplies
  else if intent || grossNegligence then
    .ordinaryLiability
  else
    .reducedLiability
end CnLaw.Semantics.TortLiabilityBoundaries
