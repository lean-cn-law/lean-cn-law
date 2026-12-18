namespace Apply32
open Inputs32 CnLaw.Semantics.LiquidatedDamagesAdjustment CnLaw.Examples.GuidingCases
open CnLaw.Interpretation
-- Link usage is the question. Dates and statuses below are explicitly synthetic.
def entry (strict : Bool) (n : Nat) : Candidate Unit :=
  { id := toString n, provisionId := "demo-use-of-reference", methods := []
    basis := ⟨.guidingCase,"observational fixture","",some 20250101,some 20260101,""⟩
    status := .admissibleOpen
    applies := fun _ => strict = false ∨ n ∈ applied
    holds := fun _ => n = 114 }
theorem references :
    linked = [585,114] ∧ applied = [114] ∧ crossRef = [585] ∧ trafficRef = [47] := by decide
theorem narrow : ConclusionAt (linked.map (entry true)) 20250101 () True := by
  refine ⟨⟨entry true 114,by simp [linked],⟨rfl,rfl,Or.inr (by decide)⟩⟩,?_⟩
  intro c m t
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  have v : i = 114 := by
    rcases t.2.2 with f|x
    · contradiction
    · exact List.mem_singleton.mp x
  exact iff_of_true v True.intro
theorem flat : ¬ConclusionAt (linked.map (entry false)) 20250101 () True ∧
    ¬ConclusionAt (linked.map (entry false)) 20250101 () False := by
  constructor
  · intro h
    have d : 585 = 114 := (h.2 (entry false 585) (by simp [linked])
      ⟨rfl,rfl,Or.inl rfl⟩).mpr True.intro
    contradiction
  · intro h
    exact (h.2 (entry false 114) (by simp [linked]) ⟨rfl,rfl,Or.inl rfl⟩).mp rfl
theorem closed (p : Prop) :
    ¬ConclusionAt (linked.map (entry true)) 20260101 () p := by
  rintro ⟨⟨c,m,h⟩,_⟩
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp m
  exact Bool.false_ne_true h.2.1
theorem pending (n day : Nat) : ¬({entry true n with status := .unverified}).eligibleAt day () :=
  fun h => Bool.false_ne_true h.1

theorem defaultRule (x : LdAdjustmentInput) :
    ordinarilyDenyReduction x = (badFaith && (x.request == .decrease) && x.maliciousBreach) := rfl
theorem rate (a l : Nat) : (thresholdCue && isExcessiveLd a l) = true ↔ 10*a > 13*l := by
  exact Bridge27.ld a l
def road (keep ex : Bool) (x : Encounter) :=
  (moving x || (standing && keep)) && !(exceptionCue && ex && x.signal)
theorem correct (x : Encounter) : road true true x = stopDuty x := by
  cases x with
  | mk m s => cases m <;> cases s <;> decide
theorem cancel :
    let t := invited
    road false true t = stopDuty t ∧ road true false t ≠ stopDuty t ∧
    road false false t = stopDuty t ∧ road false false gc90 ≠ stopDuty gc90 := by decide

def gate (x : Stream189) : Prop :=
  x.activeExclusive = some true ∧ x.similarElsewhere = some true ∧
  hasConsent = true ∧ x.consent = some false ∧ x.reductionRequested = some true ∧
  x.lossHardToDetermine = some true ∧ hasIncome = true ∧ x.benefitEstablished = some true
theorem use (x : Stream189) : route189 x = .mayConsiderBenefit ↔ gate x := by
  rw [Bridge27.benefit]
  simp [gate,hasConsent,hasIncome]
theorem missing :
    route189 {sample189 with consent := none} = .missing ∧
    route189 {sample189 with consent := some false} = .mayConsiderBenefit ∧
    route189 {sample189 with benefitEstablished := none} = .benefitEvidenceNeeded := by decide
end Apply32

#print axioms Apply32.references
#print axioms Apply32.narrow
#print axioms Apply32.flat
#print axioms Apply32.closed
#print axioms Apply32.pending
#print axioms Apply32.defaultRule
#print axioms Apply32.rate
#print axioms Apply32.correct
#print axioms Apply32.cancel
#print axioms Apply32.use
#print axioms Apply32.missing
