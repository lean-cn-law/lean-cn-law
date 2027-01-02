namespace Applications36
open CnLaw.Interpretation CnLaw.Examples.GuidingCases CnLaw.Semantics.TortLiabilityBoundaries
variable {F : Type}

/-- Interval endpoints are themselves possible. No unrecorded coupling assumption. -/
theorem robust (lo hi : List (Candidate F)) (sub : lo ⊆ hi)
    (day : Nat) (f : F) (p : Prop) :
    (∀ s : List (Candidate F), lo ⊆ s → s ⊆ hi → ConclusionAt s day f p) ↔
    (∃ t ∈ lo, t.eligibleAt day f) ∧
    (∀ t ∈ hi, t.eligibleAt day f → (t.holds f ↔ p)) := by
  constructor
  · intro h
    exact ⟨(h lo (fun {_} a => a) sub).1,(h hi sub (fun {_} a => a)).2⟩
  · rintro ⟨⟨t,mem,eligible⟩,agree⟩ s low high
    exact ⟨⟨t,low mem,eligible⟩,fun u m => agree u (high m)⟩

theorem pending (c : Candidate F) (d : Nat) (f : F) (p : Prop)
    (st : c.status = .unverified) : ¬ConclusionAt [c] d f p := by
  rintro ⟨⟨t,m,h⟩,_⟩
  obtain rfl := List.mem_singleton.mp m
  have cur := h.1
  unfold Candidate.isCurrent at cur
  rw [st] at cur
  cases cur

def item (st : CandidateStatus) (b : Bool) : Candidate Bool :=
  { id := if b then "support" else "challenge", provisionId := "scope-test",
    methods := [.literal], basis := {kind := .counterfactualOrDraft,sourceTitle := "fixture", effectiveDate := some 20200101, endDate := some 20210101},
    status := st, applies := fun x => x = true, holds := fun _ => b = true }

theorem eligibility (s : CandidateStatus) (b : Bool) (d : Nat) (x : Bool) :
    (item s b).eligibleAt d x ↔
    s.inCurrentRuleSet = true ∧ (20200101 ≤ d ∧ d < 20210101) ∧ x = true := by
  simp [Candidate.eligibleAt,Candidate.isCurrent,item,AuthorityBasis.activeOn]

def yes := item .admissibleOpen true
def no := item .admissibleOpen false
theorem narrowOnly : ConclusionAt [yes] 20200101 true True ∧
    ¬ ConclusionAt [yes,no] 20200101 true True ∧
    ¬ ConclusionAt [yes] 20210101 true True := by
  have a : yes.eligibleAt 20200101 true := (eligibility ..).mpr (by decide)
  have b : no.eligibleAt 20200101 true := (eligibility ..).mpr (by decide)
  constructor
  · refine ⟨⟨yes,by simp,a⟩,?_⟩
    intro t h _
    obtain rfl := List.mem_singleton.mp h
    exact ⟨fun _ => trivial,fun _ => rfl⟩
  constructor
  · intro h
    exact Bool.false_ne_true ((h.2 no (by simp) b).mpr trivial)
  · rintro ⟨⟨t,h,v⟩,_⟩
    obtain rfl := List.mem_singleton.mp h
    exact Nat.lt_irrefl _ ((eligibility ..).mp v).2.1.2

def g189 (a b : Bool) : Bool :=
  decide (route189 {sample189 with consent := some a, similarElsewhere := some b} =
    .mayConsiderBenefit)
theorem projection (a b : Bool) : g189 a b = (!a && b) := by
  cases a <;> cases b <;> decide
theorem concealed (a b : Bool) : g189 a b ≠ (!(a && b)) ↔ b = false := by
  cases a <;> cases b <;> decide
theorem missing : route189 {sample189 with consent := none} = .missing ∧
    route189 {sample189 with benefitEstablished := none} = .benefitEvidenceNeeded := by decide
theorem stop (e : Encounter) : stopDuty e = !e.signal := by
  obtain ⟨m,s⟩ := e
  cases m <;> rfl
def exempt (v r p i g : Bool) : Bool :=
  selfRiskParticipantOutcome v r p i g == .noLiability
theorem risk (v r p i g : Bool) :
    exempt v r p i g = (v && r && p && !(i || g)) := by
  cases v <;> cases r <;> cases p <;> cases i <;> cases g <;> decide
theorem missedIntent (v r p i g : Bool) :
    (exempt v r p i g ≠ exempt v r p false g) ↔
      v = true ∧ r = true ∧ p = true ∧ i = true ∧ g = false := by
  cases v <;> cases r <;> cases p <;> cases i <;> cases g <;> decide

def bs := [false,true]
def facts90 : List Encounter := [Motion.walking,.haltedByCar,.waiting].flatMap
  (fun m => bs.map fun s => ⟨m,s⟩)
def facts189 := bs.flatMap fun a => bs.map fun b => (a,b)
abbrev Facts := Bool × Bool × Bool × Bool × Bool
def facts1176 : List Facts := bs.flatMap fun v => bs.flatMap fun r => bs.flatMap fun p =>
  bs.flatMap fun i => bs.map fun g => (v,r,p,i,g)
def display {X : Type} (id : String) (xs : List X) (fs : List (X → Bool)) : IO Unit := do
  for f in fs do
    IO.println (id ++ " " ++ String.join (xs.map fun x => if f x then "1" else "0"))
#eval do
  display "90" facts90 [stopDuty,fun e => moving e && !e.signal,fun _ => true,fun e => !stopDuty e]
  display "189" facts189 [fun (a,b) => g189 a b,fun (a,b) => !(a && b)]
  display "1176" facts1176 [fun (v,r,p,i,g) => exempt v r p i g,
    fun (v,r,p,_,g) => exempt v r p false g,fun (v,r,p,i,_) => exempt v r p i false,
    fun (v,r,p,_,_) => exempt v r p false false,fun (v,_,p,i,g) => exempt v true p i g]
end Applications36

#print axioms Applications36.robust
#print axioms Applications36.pending
#print axioms Applications36.eligibility
#print axioms Applications36.narrowOnly
#print axioms Applications36.projection
#print axioms Applications36.concealed
#print axioms Applications36.missing
#print axioms Applications36.stop
#print axioms Applications36.risk
#print axioms Applications36.missedIntent
