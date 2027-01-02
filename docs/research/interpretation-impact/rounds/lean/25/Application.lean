namespace Application25
open CnLaw.Interpretation CnLaw.Semantics.TortLiabilityBoundaries
open CnLaw.Semantics.LiquidatedDamagesAdjustment CnLaw.Examples.GuidingCases
open Fix25 Rules25 Class25 Generated25
variable {K : Type} [DecidableEq K]

def enter (c : Code K) (x : K) := status c x = 1 ∨ status c x = 3

theorem positive (c : Code K) (x : K) :
    enter c x ↔ live (spec c) ∧ (mustHave (spec c) x ∨ optional (spec c) x) := by
  by_cases h : live (spec c)
  · simp only [enter,accepts c x h,allows c x h,h,true_and]
  · simp [enter,(conflict c x).mpr h,h]

def gate {T : Type} (src : Candidate T) (p : T → Code K) (x : K) : Candidate T :=
  {src with applies := fun t => src.applies t ∧ enter (p t) x}

theorem gated {T : Type} (src : Candidate T) (p : T → Code K) (x : K) (d : Nat) (t : T) :
    (gate src p x).eligibleAt d t ↔ src.eligibleAt d t ∧
      live (spec (p t)) ∧ (mustHave (spec (p t)) x ∨ optional (spec (p t)) x) := by
  simp only [Candidate.eligibleAt,Candidate.isCurrent,gate,positive,and_assoc]

def expired : AuthorityBasis :=
  { kind := .statutoryText, sourceTitle := "Contract Law (end boundary only)", endDate := some 20210101 }
def ct : AuthorityBasis :=
  { kind := .judicialInterpretation, sourceTitle := "Contract interpretation Art. 69",
    effectiveDate := some 20231205 }

theorem endOpen (d : Nat) : expired.activeOn d = true ↔ d < 20210101 := by
  simp [expired,AuthorityBasis.activeOn]
theorem startClosed (d : Nat) : ct.activeOn d = true ↔ 20231205 ≤ d := by
  simp [ct,AuthorityBasis.activeOn]

theorem rolesApart : expired.activeOn 20231206 = false ∧ status fP 0 = 2 ∧ status fP 1 = 1 ∧
    status fP 3 = 3 ∧ status fP 2 = 0 := by decide
theorem calendar : status fP20201231 0 = 0 ∧ status fP20210101 0 = 2 ∧ status fP20210102 0 = 2 ∧
    status fC20231204 6 = 0 ∧ status fC20231205 6 = 1 ∧ status fC20231206 6 = 1 := by decide
theorem exceptionOnly : status fG 4 = 3 ∧ status fHa 4 = 2 ∧ status fHb 4 = 2 ∧
    status fHc 4 = 2 ∧ status fHa 2 = 0 ∧ status fU 4 = 0 := by decide
theorem indirect : status fS 5 = 1 ∧ status fS 2 = 1 ∧ status fF 5 = 2 ∧
    status fF 4 = 2 ∧ status fF 2 = 2 ∧ status fF 1 = 0 := by decide
theorem reject : status fX 5 = 4 ∧ status fY 6 = 4 := by decide

def selectCT (pending : Bool) := if pending then fC else fR
def threshold (v loss : Nat) : Candidate Bool :=
  { id := "numeric-probe", provisionId := "contract", methods := [.literal], basis := ct
    status := .admissibleOpen, applies := fun _ => True,
    holds := fun _ => isExcessiveLd v loss = true }
theorem ctFilter (v loss d : Nat) (b : Bool) :
    (gate (threshold v loss) selectCT 6).eligibleAt d b ↔ 20231205 ≤ d ∧ b = true := by
  have he : enter (selectCT b) 6 ↔ b = true := by
    cases b <;> unfold enter <;> decide
  simp [gate,Candidate.eligibleAt,Candidate.isCurrent,threshold,
    CandidateStatus.inCurrentRuleSet,startClosed,he]

theorem noDayFilter :
    ¬ ∃ onlyDay : Nat → Prop, ∀ b : Bool, onlyDay 20231206 ↔
      (gate (threshold 131 100) selectCT 6).eligibleAt 20231206 b := by
  rintro ⟨_,h⟩
  have t := (h true).mpr ((ctFilter _ _ _ _).mpr ⟨by decide,rfl⟩)
  exact Bool.false_ne_true ((ctFilter _ _ _ _).mp ((h false).mp t)).2

theorem ctModel : isExcessiveLd 130 100 = false ∧ isExcessiveLd 131 100 = true ∧
    status fC 6 = 1 ∧ status fR 6 = 2 := by decide
theorem risk (intent gross : Bool) :
    selfRiskParticipantOutcome true true true intent gross = .noLiability ↔
      intent = false ∧ gross = false := by cases intent <;> cases gross <;> decide
theorem riskControl :
    selfRiskParticipantOutcome true true false false false = .otherLawApplies ∧
    selfRiskParticipantOutcome true true true false true = .ordinaryLiability := by decide
theorem ref189 : route189 sample189 = .mayConsiderBenefit ∧ status f189 7 = 1 ∧
    status f189 8 = 1 ∧ status f189 6 = 0 ∧ status f189 2 = 0 := by decide
theorem traffic90 : stopDuty gc90 = true ∧ stopDuty invited = false ∧ status f90 5 = 0 ∧
    status f90 6 = 0 ∧ status f90 2 = 0 := by decide
theorem noAutoDecision : NodeObservation.compareKnown (none : Option Bool) (some false) =
    .unresolved := by decide
end Application25

#print axioms Application25.positive
#print axioms Application25.gated
#print axioms Application25.endOpen
#print axioms Application25.startClosed
#print axioms Application25.rolesApart
#print axioms Application25.calendar
#print axioms Application25.exceptionOnly
#print axioms Application25.indirect
#print axioms Application25.reject
#print axioms Application25.ctFilter
#print axioms Application25.noDayFilter
#print axioms Application25.ctModel
#print axioms Application25.risk
#print axioms Application25.riskControl
#print axioms Application25.ref189
#print axioms Application25.traffic90
#print axioms Application25.noAutoDecision
