namespace Law24
open CnLaw.Interpretation CnLaw.Interpretation.NodeObservation
open CnLaw.Examples.GuidingCases CnLaw.Semantics.PropertyOvercharge
variable {X Y : Type}
def matchCase (l r : List (Candidate X)) (d : Nat) (x : X) :=
  ∀ c ∈ l, c.eligibleAt d x → ∃ b ∈ r, b.eligibleAt d x ∧ (c.holds x ↔ b.holds x)
theorem transfer (l r : List (Candidate X)) (d : Nat) (x : X) (v : Prop)
    (a : matchCase l r d x) (b : matchCase r l d x) :
    ConclusionAt l d x v ↔ ConclusionAt r d x v := by
  have move : ∀ s t, matchCase s t d x → matchCase t s d x →
      ConclusionAt s d x v → ConclusionAt t d x v := by
    rintro s t f g ⟨⟨c,m,h⟩,k⟩
    obtain ⟨p,i,j,_⟩ := f c m h
    refine ⟨⟨p,i,j⟩,?_⟩
    intro w t' e
    obtain ⟨z,u,hz,r⟩ := g w t' e
    exact r.trans (k _ u hz)
  exact ⟨move l r a b,move r l b a⟩

theorem localDay (day : Nat) (x : Bool) :
    ConclusionAt [defaultFixture,localFixture] day x True ↔
      day < 20260501 ∨ x = false := by
  cases x <;> simp [ConclusionAt,Candidate.eligibleAt,Candidate.isCurrent,defaultFixture,
    localFixture,CandidateStatus.inCurrentRuleSet,AuthorityBasis.activeOn]

theorem sameHere [DecidableEq Y] (p q : Option Y) :
    compareKnown p q = .sameHere ↔ p = q ∧ p ≠ none := by
  cases p <;> cases q <;> simp [compareKnown]
theorem unresolved [DecidableEq Y] (p q : Option Y) :
    compareKnown p q = .unresolved ↔ p = none ∨ q = none := by
  cases p <;> cases q <;> simp [compareKnown]
  split <;> simp

theorem scopeFlip (before afterDay : Nat) (a : before < 20260501)
    (b : 20260501 ≤ afterDay) (x : Bool) :
    ((ConclusionAt [defaultFixture,localFixture] before x True ↔
      ConclusionAt [defaultFixture,localFixture] afterDay x True) ↔ x = false) := by
  simp [localDay,a,Nat.not_lt.mpr b]

theorem mask (x y : Option Bool) :
    compareKnown (andKnown (some false) x) (andKnown (some false) y) = .sameHere := by
  cases x <;> cases y <;> rfl
theorem unknownGap : compareKnown (none : Option Bool) none = .unresolved := rfl
theorem roadChanged (x : Encounter) :
    (moving x && !x.signal) ≠ stopDuty x ↔ x.motion ≠ .walking ∧ x.signal = false := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> decide
theorem roadHidden : moving gc90 = moving invited ∧ stopDuty gc90 ≠ stopDuty invited := by decide

def gate (a b c : Option Bool) := andKnown (andKnown a b) (c.map Bool.not)
def tailRule (r s t : Option Bool) : Route189 :=
  match andKnown r s with
  | none => .missing
  | some false => .breachOnly
  | some true => if t = some true then .mayConsiderBenefit else .benefitEvidenceNeeded
def routed (x : Stream189) : Route189 :=
  match gate x.activeExclusive x.similarElsewhere x.consent with
  | none => .missing
  | some false => .outside
  | some true => tailRule x.reductionRequested x.lossHardToDetermine x.benefitEstablished

theorem oldTail (r s t : Option Bool) :
    route189 ⟨some true,some true,some false,r,s,t⟩ = tailRule r s t := by
  rcases r with _|(_|_) <;> rcases s with _|(_|_) <;> rfl

theorem full189 (x : Stream189) : route189 x = routed x := by
  rcases x with ⟨a,b,c,r,s,t⟩
  rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> rcases c with _|(_|_) <;>
    first | rfl | exact oldTail r s t
theorem missingBenefit :
    route189 sample189 = .mayConsiderBenefit ∧
    route189 {sample189 with benefitEstablished := none} = .benefitEvidenceNeeded ∧
    route189 {sample189 with reductionRequested := none} = .missing := by decide

theorem feeChange (x : ChargeFacts) :
    adjustmentAuthority .strict x ≠ adjustmentAuthority .existingTerm x ↔
    (x.collectiveDecision = .no ∧ x.existingTermImplementation ≠ .no) ∨
    (x.collectiveDecision = .unknown ∧ x.existingTermImplementation = .yes) := by
  simp only [adjustmentAuthority]
  cases x.collectiveDecision <;> cases x.existingTermImplementation <;> decide

theorem feeOutput (x : ChargeFacts) :
    illegalCharge .strict x ≠ illegalCharge .existingTerm x →
      x.kind = .rateIncrease ∧ adjustmentAuthority .strict x ≠ adjustmentAuthority .existingTerm x := by
  intro ne
  cases k : x.kind <;> simp [illegalCharge,k] at ne
  exact ⟨rfl,fun equal => ne (by simp [validAdjustment,equal])⟩

def stopped : ChargeFacts := { Fee.witness with contractBreach := .yes }
theorem feeConverseFails :
    adjustmentAuthority .strict stopped ≠ adjustmentAuthority .existingTerm stopped ∧
    illegalCharge .strict stopped = illegalCharge .existingTerm stopped := by decide
end Law24

#print axioms Law24.transfer
#print axioms Law24.localDay
#print axioms Law24.sameHere
#print axioms Law24.unresolved
#print axioms Law24.scopeFlip
#print axioms Law24.mask
#print axioms Law24.unknownGap
#print axioms Law24.roadChanged
#print axioms Law24.roadHidden
#print axioms Law24.oldTail
#print axioms Law24.full189
#print axioms Law24.missingBenefit
#print axioms Law24.feeChange
#print axioms Law24.feeOutput
#print axioms Law24.feeConverseFails
