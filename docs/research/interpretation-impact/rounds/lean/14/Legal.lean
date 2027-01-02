namespace Law14
open CnLaw.Semantics.AnimalLiabilityLadder
open CnLaw.Semantics.WorkInjuryFortyEightHours
open CnLaw.Semantics.CriminalRecidivism
open Join

def dog (tier : AnimalTier) (fault : VictimFault) (proved : Bool) :=
  evaluateAnimalLiability tier fault proved != .strictFull
theorem dogBlocked (fault : VictimFault) (proved : Bool) :
    dog .prohibitedDangerous fault proved = false := by rfl
theorem dogException (fault : VictimFault) (proved : Bool) :
    dog .safetyViolation fault proved = true ↔ proved = true ∧ fault = .intent := by
  cases fault <;> cases proved <;> decide
theorem dogSwitch :
    dog .general .grossNegligence true = true ∧ dog .safetyViolation .grossNegligence true = false := by decide
theorem commuteGate (c : CommuteAccidentCase) :
    recognizedCommuteAccident .commuteAccident c = true ↔
      c.withinReasonableTime = true ∧ c.onReasonableRoute = true ∧
      c.trafficAccident = true ∧ c.notPrimarilyAtFault = true := by
  cases c with
  | mk p t r a n => cases p <;> simp [recognizedCommuteAccident,commuteOnWay,and_assoc]
theorem elapsedGate (p : Pair) (t k : Nat) :
    general p (.completed t) k = true ↔
      adultIntent p = true ∧ p.imposed ≠ .belowFixed ∧ p.warranted ≠ .belowFixed ∧ t ≤ 5 * (k+1) := by
  simp [general,elapsedSinceStart,and_assoc]
theorem unfinished (p : Pair) (k : Nat) : general p .unfinished k = false := by
  simp [general,elapsedSinceStart]
theorem youth (p : Pair) (e : Execution) (k : Nat) (u : p.prior.ageAtOffense < 18) :
    general p e k = false := by
  have n : ¬18 ≤ p.prior.ageAtOffense := Nat.not_le.mpr u
  simp [general,adultIntent,n]

-- Artificial defeasible feedback on a real model gate. No judicial loop assumed.
abbrev feedback (d : Bool) (x y : Bool) := x = (d && !y) ∧ y = !x
theorem feedbackWorld (d x y : Bool) :
    feedback d x y ↔ (x = false ∧ y = true) ∨ (d = true ∧ x = true ∧ y = false) := by
  cases d <;> cases x <;> cases y <;> decide
theorem feedbackLost (d : Bool) :
    (∃ x y, feedback d x y ∧ ¬feedback false x y) ↔ d = true := by
  constructor
  · rintro ⟨x,y,h,n⟩
    exact ((feedbackWorld d x y).mp h |>.resolve_left
      (fun z => n ((feedbackWorld false x y).mpr (.inl z)))).1
  · intro hd
    subst d
    exact ⟨true,false,by decide,by decide⟩
theorem D :
    ∃ x y, feedback (dog .general .grossNegligence true) x y ∧
    ¬feedback (dog .safetyViolation .grossNegligence true) x y :=
  ⟨true,false,by decide,by decide⟩
theorem W (p : CommutePattern) :
    (∃ x y, feedback (recognizedCommuteAccident .commuteAccident ⟨p,true,true,true,true⟩) x y ∧
      ¬feedback (recognizedCommuteAccident .commuteAccident ⟨p,true,true,true,false⟩) x y) := by
  cases p <;> exact ⟨true,false,by decide,by decide⟩
theorem K (p : Pair) (t k : Nat) :
    (∃ x y, feedback (general p (.completed t) k) x y ∧ ¬feedback (general p .unfinished k) x y) ↔
      adultIntent p = true ∧ p.imposed ≠ .belowFixed ∧ p.warranted ≠ .belowFixed ∧ t ≤ 5 * (k+1) := by
  rw [unfinished,feedbackLost,elapsedGate]
end Law14

#print axioms Law14.dogBlocked
#print axioms Law14.dogException
#print axioms Law14.dogSwitch
#print axioms Law14.commuteGate
#print axioms Law14.elapsedGate
#print axioms Law14.unfinished
#print axioms Law14.youth
#print axioms Law14.feedbackWorld
#print axioms Law14.feedbackLost
#print axioms Law14.D
#print axioms Law14.W
#print axioms Law14.K
