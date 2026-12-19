import Bridge
import Tort
import Pinned
namespace Cases42
open Source42 Back42 Bridge42
open CnLaw.Semantics.TortLiabilityBoundaries CnLaw.Examples.GuidingCases
open CnLaw.Semantics.LiquidatedDamagesAdjustment
abbrev a (i : Nat) : F Nat := .atom i
def riskCore := both (both (a 0) (a 1)) (a 2)
def fault := F.either (a 3) (a 4)
def risk := except riskCore fault
def ride := except (both riskCore (a 3)) (.either (a 4) (a 5))
def duty := both (both riskCore (a 3)) (a 4)
def nowClaim := both duty (a 5)
def stopRule : F Nat := .neg (a 0)

theorem riskExact (t : Nat → Bool) :
    eval t risk = true ↔ selfRiskParticipantOutcome (t 0) (t 1) (t 2) (t 3) (t 4) = .noLiability := by
  simp only [risk,except,riskCore,fault,conjunction,eval,a,selfRiskParticipantOutcome]
  cases t 0 <;> cases t 1 <;> cases t 2 <;> cases t 3 <;> cases t 4 <;> decide
theorem rideExact (t : Nat → Bool) :
    eval t ride = true ↔ goodSamaritanRideOutcome (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) = .reducedLiability := by
  simp only [ride,except,riskCore,conjunction,eval,a,goodSamaritanRideOutcome]
  cases t 0 <;> cases t 1 <;> cases t 2 <;> cases t 3 <;> cases t 4 <;> cases t 5 <;> decide
theorem organizerSplit :
    organizerRoute true = .applySafetyProvisions ∧ organizerRoute false = .notOrganizer := by decide
theorem dutyExact (t : Nat → Bool) :
    eval t duty = recourseAgainstThirdParty
      (safetyObligationOutcome (t 0) (t 1) (t 2) (t 3) (t 4)) := by
  simp only [duty,riskCore,conjunction,eval,a,safetyObligationOutcome,recourseAgainstThirdParty]
  cases t 0 <;> cases t 1 <;> cases t 2 <;> cases t 3 <;> cases t 4 <;> decide
theorem nowExact (t : Nat → Bool) :
    eval t nowClaim = (recourseAgainstThirdParty
      (safetyObligationOutcome (t 0) (t 1) (t 2) (t 3) (t 4)) && t 5) := by
  rw [nowClaim,conjunction,dutyExact]; rfl

abbrev State := LiabilityOutcome × Bool
def accrued (p : State) := p.1 = .supplementaryLiability ∧ p.2 = true
theorem informationLost : ¬∃ d : LiabilityOutcome → Prop, ∀ p : State, accrued p ↔ d p.1 :=
  R42C.shared_frontend_obstruction Prod.fst accrued (.supplementaryLiability,true)
    (.supplementaryLiability,false) rfl ⟨rfl,rfl⟩ (fun h => Bool.false_ne_true h.2)
theorem visible (p : State) :
    R42B.upper Prod.fst (fun (_ : Unit) => accrued) p ↔ recourseAgainstThirdParty p.1 = true := by
  rw [recourseAgainstThirdParty,beq_iff_eq]
  constructor
  · rintro ⟨_,q,e,s⟩
    exact s.symm.trans e.1
  · intro h
    exact ⟨(),(p.1,true),⟨h,rfl⟩,rfl⟩
theorem minimal (b : LiabilityOutcome → Prop) :
    (∀ p : State, recourseAgainstThirdParty p.1 = true → b p.1) ↔
      ∀ p : State, accrued p → b p.1 := by
  simp only [← visible]
  have z := R42B.upper_least Prod.fst (fun (_ : Unit) => accrued) b
  exact z.trans ⟨fun h => h (),fun h _ => h⟩
theorem afterLabel :
    let gs : List (List (Mark Bool)) := [[.ban false,.yes true]]
    (∀ x, x ≠ true → can (both (build true gs) (.atom x)) true = false) ∧
    (∃ t, accepts t gs ∧ t false = false) := by
  dsimp only
  constructor
  · apply (checkOnly true _ (· = true)).mpr
    intro t h x e
    simp [accepts,holds] at h
    cases x
    · exact (Bool.false_ne_true (h.1.symm.trans e)).elim
    · rfl
  · exact ⟨id,by simp [accepts,holds],rfl⟩

theorem signalExact (t : Nat → Bool) (m : Motion) :
    eval t stopRule = stopDuty ⟨m,t 0⟩ := by cases m <;> rfl
theorem twoQuestions (benefit : Option Bool) :
    let v := route189 ⟨some true,some true,some false,some true,some true,benefit⟩
    (v = .mayConsiderBenefit ∨ v = .benefitEvidenceNeeded) ∧
      (v = .mayConsiderBenefit ↔ benefit = some true) := by
  cases benefit with
  | none => decide
  | some b => cases b <;> decide

theorem ordinaryOnly :
    let i : LdAdjustmentInput := ⟨some 131,100,.decrease,false,true,none⟩
    let j := {i with awardFen := some 100}
    isExcessiveLd 130 100 = false ∧ isExcessiveLd 131 100 = true ∧
      ordinarilyDenyReduction i = true ∧ ordinarilyDenyReduction j = true ∧ i.awardFen ≠ j.awardFen := by
  decide

theorem directional :
    gap nowClaim duty = false ∧ gap duty nowClaim = true ∧
    gap risk (except riskCore (a 3)) = false ∧ gap (except riskCore (a 3)) risk = true ∧
    gap stopRule (topF 0) = false ∧ gap (topF 0) stopRule = true := by decide

theorem actorSwap :
    gap risk (except riskCore (.either (a 5) (a 6))) = true ∧
    gap (except riskCore (.either (a 5) (a 6))) risk = true := by decide

theorem clash : can (both (a 0) (.neg (a 0))) true = false := by decide

end Cases42

#print axioms Cases42.riskExact
#print axioms Cases42.rideExact
#print axioms Cases42.organizerSplit
#print axioms Cases42.dutyExact
#print axioms Cases42.nowExact
#print axioms Cases42.informationLost
#print axioms Cases42.visible
#print axioms Cases42.minimal
#print axioms Cases42.afterLabel
#print axioms Cases42.signalExact
#print axioms Cases42.twoQuestions
#print axioms Cases42.ordinaryOnly
#print axioms Cases42.directional
#print axioms Cases42.actorSwap
#print axioms Cases42.clash
