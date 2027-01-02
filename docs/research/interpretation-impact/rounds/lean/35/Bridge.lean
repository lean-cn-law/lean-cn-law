namespace Bridge35
open CnLaw.Interpretation CnLaw.Examples.GuidingCases CnLaw.Semantics.TortLiabilityBoundaries
open Forest35 Scope35

variable {F K A : Type}

theorem checked (xs : List (Tree K)) (tag : Tree K → Candidate F)
    (day : Nat) (f : F) (p : Prop) :
    ConclusionAt (xs.map tag) day f p ↔
      (∃ t ∈ xs, (tag t).eligibleAt day f) ∧
      (∀ t ∈ xs, (tag t).eligibleAt day f → ((tag t).holds f ↔ p)) := by
  constructor
  · rintro ⟨⟨c,m,h⟩,cons⟩
    obtain ⟨t,tin,rfl⟩ := List.mem_map.mp m
    exact ⟨⟨t,tin,h⟩,fun x mem => cons _ (List.mem_map.mpr ⟨x,mem,rfl⟩)⟩
  · rintro ⟨⟨t,m,h⟩,cons⟩
    refine ⟨⟨tag t,List.mem_map.mpr ⟨t,m,rfl⟩,h⟩,?_⟩
    intro x u
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp u
    exact cons _ mem

theorem pending (xs : List (Tree K)) (tag : Tree K → Candidate F)
    (u : ∀ t ∈ xs, (tag t).status = .unverified)
    (day : Nat) (f : F) (p : Prop) : ¬ConclusionAt (xs.map tag) day f p := by
  intro con
  obtain ⟨t,m,el⟩ := ((checked ..).mp con).1
  have nope := el.1
  unfold Candidate.isCurrent at nope
  rw [u t m] at nope
  cases nope

theorem joinExact [DecidableEq A] (d : List (Tok K)) (w : Tok K → List A) (s : List A)
    (o c : K → Bool) (tag : Tree K → Candidate F) (day : Nat) (f : F) (p : Prop) :
    ConclusionAt ((build d w s o c).map tag) day f p ↔
      (∃ t, (licensed d w s t ∧ starts o t = false ∧ edges o c t) ∧ (tag t).eligibleAt day f) ∧
      (∀ t, (licensed d w s t ∧ starts o t = false ∧ edges o c t) →
        (tag t).eligibleAt day f → ((tag t).holds f ↔ p)) := by
  rw [checked]
  simp only [buildExact]

theorem sameHereLimit : NodeObservation.compareKnown (none : Option Bool) none = .unresolved ∧
    NodeObservation.compareKnown (some true) (some true) = .sameHere ∧
    NodeObservation.compareKnown (some true) (some false) = .distinguished := by decide

/-- Authorization in 189 is separate from performing the acts at another platform. -/
def narrow (a b : Bool) := (!a) && b
def wide (a b : Bool) := !(a && b)
theorem wideChange (a b : Bool) : narrow a b ≠ wide a b ↔ b = false := by
  cases a <;> cases b <;> decide

def fix189 (a b : Bool) : Stream189 :=
  { sample189 with consent := some a, similarElsewhere := some b }

theorem model189 (a b : Bool) :
    route189 (fix189 a b) = .mayConsiderBenefit ↔ narrow a b = true := by
  cases a <;> cases b <;> decide

theorem separate189 (a : Bool) :
    route189 (fix189 a false) = .outside ∧ wide a false = true := by
  cases a <;> decide

theorem absence189 :
    route189 {sample189 with consent := none} = .missing ∧
    route189 {sample189 with consent := some false} = .mayConsiderBenefit ∧
    route189 {sample189 with benefitEstablished := none} = .benefitEvidenceNeeded := by decide

/-- 90 is a fixed encounter. The separate-world extension below is an experiment. -/
theorem model90 (e : Encounter) : stopDuty e = !e.signal := by
  obtain ⟨m,s⟩ := e
  cases m <;> rfl

theorem cases90 : stopDuty gc90 = true ∧ stopDuty invited = false := by decide

theorem lifted90 (R stop wave : F → Prop) (s : Prop) :
    (((∀ f, R f → stop f) ∧ ¬s) ↔ (∀ f, R f → stop f ∧ ¬wave f)) ↔
      ((∀ f, R f → stop f) → (¬s ↔ ∀ f, R f → ¬wave f)) := by
  constructor
  · intro h all
    exact ⟨fun no x rx => (h.mp ⟨all,no⟩ x rx).2,
      fun nw => (h.mpr fun x rx => ⟨all x rx,nw x rx⟩).2⟩
  · intro h
    constructor
    · rintro ⟨all,no⟩ x rx
      exact ⟨all x rx,(h all).mp no x rx⟩
    · intro both
      have all := fun x rx => (both x rx).1
      exact ⟨all,(h all).mpr fun x rx => (both x rx).2⟩

theorem varied90 : ((∀ _ : Bool, True) ∧ ¬False) ∧
    ¬(∀ b : Bool, True ∧ ¬(b = true)) := by
  exact ⟨⟨fun _ => trivial,id⟩,fun h => (h true).2 rfl⟩

/-- Technical projection of a participant's exemption, not an actual finding. -/
theorem model1176 (v r p i g : Bool) :
    (selfRiskParticipantOutcome v r p i g == .noLiability) =
       (v && r && p && !(i || g)) := by
  cases v <;> cases r <;> cases p <;> cases i <;> cases g <;> decide

theorem masked1176 (v r p i g : Bool) :
    ((selfRiskParticipantOutcome (!v) r p i g == .noLiability) ≠
       (!(v && r) && p && !i && !g)) ↔
    r = false ∧ p = true ∧ i = false ∧ g = false := by
  rw [model1176]
  cases v <;> cases r <;> cases p <;> cases i <;> cases g <;> decide

theorem onRisk1176 (v p i g : Bool) :
    (selfRiskParticipantOutcome (!v) true p i g == .noLiability) =
       (!(v && true) && p && !i && !g) := by
  rw [model1176]
  cases v <;> cases p <;> cases i <;> cases g <;> decide

end Bridge35

#print axioms Bridge35.checked
#print axioms Bridge35.pending
#print axioms Bridge35.joinExact
#print axioms Bridge35.sameHereLimit
#print axioms Bridge35.wideChange
#print axioms Bridge35.model189
#print axioms Bridge35.separate189
#print axioms Bridge35.absence189
#print axioms Bridge35.model90
#print axioms Bridge35.cases90
#print axioms Bridge35.lifted90
#print axioms Bridge35.varied90
#print axioms Bridge35.model1176
#print axioms Bridge35.masked1176
#print axioms Bridge35.onRisk1176
