namespace Bridge27
open CnLaw.Semantics.TortLiabilityBoundaries CnLaw.Semantics.LiquidatedDamagesAdjustment
open CnLaw.Examples.GuidingCases CnLaw.Interpretation

theorem risk (v r a i g : Bool) :
    selfRiskParticipantOutcome v r a i g = .noLiability ↔
    v = true ∧ r = true ∧ a = true ∧ i = false ∧ g = false := by
  cases v <;> cases r <;> cases a <;> cases i <;> cases g <;> decide

def blindModel (v r a i : Bool) := v && r && a && !i
def blindOracle (v r a i : Bool) := if i then false else (a && v && r)
theorem green (v r a i : Bool) :
    blindModel v r a i = true ↔ v = true ∧ r = true ∧ a = true ∧ i = false := by
  simp [blindModel,and_assoc]
theorem blindPass (v r a i : Bool) : blindModel v r a i = blindOracle v r a i := by
  cases v <;> cases r <;> cases a <;> cases i <;> decide
theorem independentReject (v r a i g : Bool) :
    (blindModel v r a i = true ∧ selfRiskParticipantOutcome v r a i g ≠ .noLiability) ↔
    (v = true ∧ r = true ∧ a = true ∧ i = false ∧ g = true) := by
  cases v <;> cases r <;> cases a <;> cases i <;> cases g <;> decide

theorem stop (x : Encounter) : stopDuty x = true ↔ x.signal = false := by
  cases x with
  | mk m s => cases m <;> cases s <;> decide
theorem cg90 : stopDuty gc90 = true ∧ moving gc90 = false ∧ stopDuty invited = false := by decide
theorem cg189 : route189 sample189 = .mayConsiderBenefit ∧
    route189 { sample189 with consent := none } = .missing ∧
    route189 { sample189 with benefitEstablished := none } = .benefitEvidenceNeeded := by decide
theorem benefit (x : Stream189) :
    route189 x = .mayConsiderBenefit ↔
    x.activeExclusive = some true ∧ x.similarElsewhere = some true ∧
    x.consent = some false ∧ x.reductionRequested = some true ∧
    x.lossHardToDetermine = some true ∧ x.benefitEstablished = some true := by
  unfold route189
  split <;> simp_all
  split <;> simp_all

theorem ld (a l : Nat) : isExcessiveLd a l = true ↔ 10*a > 13*l := by simp [isExcessiveLd]
theorem endpoint : isExcessiveLd 130 100 = false ∧ isExcessiveLd 131 100 = true := by decide

theorem eligible {C : Type} (x : Candidate C) (d : Nat) (f : C) :
    x.eligibleAt d f ↔ x.status.inCurrentRuleSet = true ∧ x.basis.activeOn d = true ∧ x.applies f :=
  Iff.rfl
theorem blank {C : Type} (xs : List (Candidate C)) (d : Nat) (f : C)
    (noneHere : ∀ a ∈ xs, ¬a.eligibleAt d f) (p : Prop) : ¬ ConclusionAt xs d f p := by
  rintro ⟨⟨a,ha,e⟩,_⟩
  exact noneHere a ha e
theorem noComparison : NodeObservation.compareKnown (none : Option Bool) (some false) = .unresolved ∧
    NodeObservation.andKnown none (some false) = some false ∧
    NodeObservation.andKnown none (some true) = none := by decide
end Bridge27

#print axioms Bridge27.risk
#print axioms Bridge27.green
#print axioms Bridge27.blindPass
#print axioms Bridge27.independentReject
#print axioms Bridge27.stop
#print axioms Bridge27.cg90
#print axioms Bridge27.cg189
#print axioms Bridge27.benefit
#print axioms Bridge27.ld
#print axioms Bridge27.endpoint
#print axioms Bridge27.eligible
#print axioms Bridge27.blank
#print axioms Bridge27.noComparison
