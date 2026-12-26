namespace Connect28
open Atom28 Text28 CnLaw.Semantics.TortLiabilityBoundaries CnLaw.Examples.GuidingCases
theorem playerMatch (x : Key → Bool) :
    eval x player = true ↔ selfRiskParticipantOutcome (x .voluntary) (x .risky)
        (x .participantHarm) (x .intent) (x .gross) = .noLiability := by
  rw [Bridge27.risk]
  simp [player,eval,and_assoc]

def liability (x : Key → Bool) :=
  safetyObligationOutcome (x .covered) (x .role) (x .failed) (x .harm) (x .thirdParty)
theorem kind (x : Key → Bool) :
    eval x org = recourseAgainstThirdParty (liability x) := by
  unfold liability
  rw [Bind28.covered]
  rfl
theorem timePoint (x : Key → Bool) :
    eval x stage = (recourseAgainstThirdParty (liability x) && x .afterBearing) := by
  rw [←kind]
  rfl
theorem splitQuery (x : Key → Bool) :
    eval x org ≠ eval x stage ↔ eval x org = true ∧ x .afterBearing = false := by
  change eval x org ≠ (eval x org && x .afterBearing) ↔ _
  cases eval x org <;> cases x .afterBearing <;> decide

theorem signal (x : Key → Bool) (m : Motion) :
    eval x stop = true ↔ stopDuty ⟨m,x .signal⟩ = true := by
  rw [Bridge27.stop]
  simp [eval,stop]

def bind (x : Stream189) (other : Key → Bool) : Key → Bool
  | .exclusive => x.activeExclusive == some true
  | .similar => x.similarElsewhere == some true
  | .noConsent => x.consent == some false
  | .requested => x.reductionRequested == some true
  | .lossHard => x.lossHardToDetermine == some true
  | .benefitProven => x.benefitEstablished == some true
  | k => other k
theorem incomeMatch (x : Stream189) (z : Key → Bool) :
    eval (bind x z) income = true ↔ route189 x = .mayConsiderBenefit := by
  rw [Bridge27.benefit]
  simp only [income,eval,bind,Bool.and_eq_true,beq_iff_eq]
  simp only [and_assoc,and_left_comm,and_comm]
theorem missingConsent (z : Key → Bool) :
    bind { sample189 with consent := none } z .noConsent = false := rfl
end Connect28

#print axioms Connect28.playerMatch
#print axioms Connect28.kind
#print axioms Connect28.timePoint
#print axioms Connect28.splitQuery
#print axioms Connect28.signal
#print axioms Connect28.incomeMatch
#print axioms Connect28.missingConsent
