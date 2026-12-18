namespace Bridge33
open CnLaw.Semantics.TortLiabilityBoundaries CnLaw.Semantics.LiquidatedDamagesAdjustment
open CnLaw.Interpretation CnLaw.Examples.GuidingCases
open Alias33

theorem excludedAnswer {C : Type} (xs : List (Candidate C)) (d : Nat) (f : C) :
    ConclusionAt xs d f False ↔ (∃ x ∈ xs, x.eligibleAt d f) ∧
      ¬ ∃ x ∈ xs, x.eligibleAt d f ∧ x.holds f := by simp [ConclusionAt]
def alt (t : CandidateStatus) : Candidate Bool :=
  { id := "status", provisionId := "calibration", methods := [],
    basis := ⟨.guidingCase, "synthetic", "", some 20220101, some 20250101, ""⟩,
    status := t, applies := fun _ => True, holds := fun _ => True }
def against : Candidate Bool :=
  { alt .activeAuthoritative with id := "against", holds := fun _ => False }
theorem restricted : ConclusionAt [against,alt .unverified] 20240101 true False := by
  rw [excludedAnswer]
  refine ⟨⟨against,by simp,by exact ⟨rfl,rfl,trivial⟩⟩,?_⟩
  rintro ⟨c,m,h,k⟩
  simp at m
  rcases m with rfl|rfl
  · exact k
  · exact Bool.noConfusion h.1
theorem activated : ¬ConclusionAt [against,alt .admissibleOpen] 20240101 true False := by
  rw [excludedAnswer]
  intro h
  exact h.2 ⟨alt .admissibleOpen,by simp,⟨rfl,rfl,trivial⟩,trivial⟩
theorem inactiveStillNotNegative (p : Prop) :
    ¬ ConclusionAt [against,alt .admissibleOpen] 20250101 true p := by
  apply Bridge27.blank
  intro c m e
  simp at m
  rcases m with rfl|rfl <;> exact Bool.noConfusion e.2.1

def shield (participant v r a i g : Bool) :=
  participant = true ∧ selfRiskParticipantOutcome v r a i g = .noLiability
theorem shieldPath (p v r a i g : Bool) :
    shield p v r a i g ↔ p = true ∧ v = true ∧ r = true ∧ a = true ∧ i = false ∧ g = false := by
  rw [shield,Bridge27.risk]
theorem noRoleFree :
    ¬∃ e, Exact (fun _ : Bool => True) (fun p => ¬shield p true true true false false)
         (fun _ => selfRiskParticipantOutcome true true true false false) e := by
  rw [identifiable]
  exact fun h => h ⟨false,true,trivial,trivial,rfl,fun a => Bool.noConfusion a.1,
    fun k => k ⟨rfl,rfl⟩⟩
def invalid506 (ex injury damage intent gross : Bool) :=
  ex && (injury || (damage && (intent || gross)))
theorem invalid506_iff (e h d i g : Bool) :
    invalid506 e h d i g = true ↔ e = true ∧ (h = true ∨ (d = true ∧ (i = true ∨ g = true))) := by
  simp [invalid506]
theorem sameWords :
    invalid506 true false true false true = true ∧
    ¬shield true true true true false true ∧
    selfRiskParticipantOutcome true true true false true = .ordinaryLiability := by
  exact ⟨rfl,fun h => by have k := ((shieldPath ..).mp h).2.2.2.2.2; contradiction,rfl⟩

def row64 (award : Option Nat) : LdAdjustmentInput :=
  ⟨some 131,100,.decrease,true,true,award⟩
def sole (x : LdAdjustmentInput) (other : Bool) :=
  x.noAdjustmentClause = true ∧ other = false
theorem noSoleKey (x : LdAdjustmentInput) (h : x.noAdjustmentClause = true) :
    ¬∃ e, Exact (fun _ : Bool => True) (sole x) (fun _ => x) e := by
  rw [identifiable]
  exact fun a => a ⟨false,true,trivial,trivial,rfl,⟨h,rfl⟩,fun p => Bool.noConfusion p.2⟩
theorem notAward : isExcessiveLd 131 100 = true ∧
    ordinarilyDenyReduction (row64 none) = true ∧ adjustedLdReferenceFen (row64 none) = none ∧
    adjustedLdReferenceFen (row64 (some 131)) = some 131 ∧
    adjustedLdReferenceFen (row64 (some 100)) = some 100 := by decide
theorem signal (x : Encounter) : stopDuty x = false ↔ x.signal = true := by
  cases x with
  | mk m s => cases m <;> cases s <;> decide
theorem motionInsufficient (m : Motion) :
    ¬∃ e, Exact (fun _ : Bool => True) (fun s => stopDuty ⟨m,s⟩ = false)
         (fun s => moving ⟨m,s⟩) e := by
  rw [identifiable]
  exact fun a => a ⟨true,false,trivial,trivial,rfl,(signal _).mpr rfl,
    fun p => Bool.noConfusion ((signal _).mp p)⟩

def comp (a b : Option Bool) := a = none ∨ a = b
def extension (x y : Stream189) :=
  comp x.activeExclusive y.activeExclusive ∧ comp x.similarElsewhere y.similarElsewhere ∧
  comp x.consent y.consent ∧ comp x.reductionRequested y.reductionRequested ∧
  comp x.lossHardToDetermine y.lossHardToDetermine ∧ comp x.benefitEstablished y.benefitEstablished
theorem forcedProfile (y : Stream189) :
    route189 y = .mayConsiderBenefit ↔ y = sample189 := by
  rw [Bridge27.benefit]
  cases y
  simp [sample189]
theorem possible189 (x : Stream189) :
    (∃ y, extension x y ∧ route189 y = .mayConsiderBenefit) ↔ extension x sample189 := by
  simp [forcedProfile]
theorem missingSplit :
    (∃ y, extension {sample189 with consent := none} y ∧ route189 y = .mayConsiderBenefit) ∧
    (¬∃ y, extension {sample189 with consent := some true} y ∧ route189 y = .mayConsiderBenefit) ∧
    route189 {sample189 with consent := none} = .missing ∧
    route189 {sample189 with consent := some true} = .outside := by
  simp only [possible189]
  simp [extension,comp,sample189,route189]
theorem missingNotEnough :
    ∃ a b, route189 a = .missing ∧ route189 b = .missing ∧
      extension a sample189 ∧ ¬extension b sample189 := by
  refine ⟨{sample189 with consent := none},
    {sample189 with consent := none, reductionRequested := some false},rfl,rfl,?_⟩
  simp [extension,comp,sample189]
end Bridge33

#print axioms Bridge33.excludedAnswer
#print axioms Bridge33.restricted
#print axioms Bridge33.activated
#print axioms Bridge33.inactiveStillNotNegative
#print axioms Bridge33.shieldPath
#print axioms Bridge33.noRoleFree
#print axioms Bridge33.invalid506_iff
#print axioms Bridge33.sameWords
#print axioms Bridge33.noSoleKey
#print axioms Bridge33.notAward
#print axioms Bridge33.signal
#print axioms Bridge33.motionInsufficient
#print axioms Bridge33.forcedProfile
#print axioms Bridge33.possible189
#print axioms Bridge33.missingSplit
#print axioms Bridge33.missingNotEnough
