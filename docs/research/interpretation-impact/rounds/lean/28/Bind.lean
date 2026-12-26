namespace Bind28
open CnLaw.Semantics.TortLiabilityBoundaries CnLaw.Examples.GuidingCases CnLaw.Interpretation
open Chain28
def run (xs : List Bool) := xs.foldl Bool.and true
def late (c o f h t paid : Bool) :=
  recourseAgainstThirdParty (safetyObligationOutcome c o f h t) && paid

theorem player (v r a i g : Bool) :
    selfRiskParticipantOutcome v r a i g = .noLiability ↔ run [v,r,a,!i,!g] = true := by
  rw [Bridge27.risk]
  simp [run,and_assoc]

theorem route (o : Bool) : organizerRoute o = .applySafetyProvisions ↔ o = true := by
  cases o <;> decide

theorem covered (c o f h t : Bool) :
    recourseAgainstThirdParty (safetyObligationOutcome c o f h t) =
       run [c,o,f,h,t] := by
  cases c <;> cases o <;> cases f <;> cases h <;> cases t <;> decide
theorem staged (c o f h t paid : Bool) :
    late c o f h t paid = run [c,o,f,h,t,paid] := by
  unfold late
  rw [covered]
  rfl

theorem distinction (c o f h t paid : Bool) :
    (recourseAgainstThirdParty (safetyObligationOutcome c o f h t) = true ∧
        late c o f h t paid = false) ↔
      (c = true ∧ o = true ∧ f = true ∧ h = true ∧ t = true ∧ paid = false) := by
  unfold late
  rw [covered]
  simp only [run,allTrue]
  cases c <;> cases o <;> cases f <;> cases h <;> cases t <;> cases paid <;> decide

theorem independentRoles :
    selfRiskParticipantOutcome true true true false false = .noLiability ∧
    organizerRoute true = .applySafetyProvisions ∧
    safetyObligationOutcome true true true true true = .supplementaryLiability := by decide

theorem traffic (x : Encounter) : stopDuty x = true ↔ run [!x.signal] = true := by
  rw [Bridge27.stop]
  simp [run]

def items (x : Stream189) := [x.activeExclusive == some true,x.similarElsewhere == some true,
    x.consent == some false,x.reductionRequested == some true,
    x.lossHardToDetermine == some true,x.benefitEstablished == some true]
theorem stream (x : Stream189) : route189 x = .mayConsiderBenefit ↔ run (items x) = true := by
  rw [Bridge27.benefit]
  simp [run,and_assoc,items]

theorem eligible {C : Type} (x : Candidate C) (d : Nat) (f : C) [Decidable (x.applies f)] :
    x.eligibleAt d f ↔ run [x.isCurrent,x.basis.activeOn d,decide (x.applies f)] = true := by
  simp [run,and_assoc,Candidate.eligibleAt]
theorem cross (x : Stream189) :
    route189 x = .mayConsiderBenefit ↔ ∃ trace, legal Bool.and true (items x) trace true := by
  rw [stream,eliminate]
  exact eq_comm
end Bind28

#print axioms Bind28.player
#print axioms Bind28.route
#print axioms Bind28.covered
#print axioms Bind28.staged
#print axioms Bind28.distinction
#print axioms Bind28.independentRoles
#print axioms Bind28.traffic
#print axioms Bind28.stream
#print axioms Bind28.eligible
#print axioms Bind28.cross
