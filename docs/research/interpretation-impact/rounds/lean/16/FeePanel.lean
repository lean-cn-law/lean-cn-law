namespace Fee16
open CnLaw.Semantics.PropertyOvercharge
open Panel16
-- No legal status is claimed for this deliberately injected dispatch error.
def uncertain : ChargeFacts := { Fee.witness with collectiveDecision := .unknown }
def branch (f : ChargeFacts) : AdjustmentReading :=
  if f.collectiveDecision = .unknown then .strict else .existingTerm
def model (r : Option AdjustmentReading) (f : ChargeFacts) : Evidence :=
  illegalCharge (r.getD (branch f)) f
def old : List (Option AdjustmentReading) := [some .strict,some .existingTerm]
theorem eachFact (f : ChargeFacts) : ∃ r ∈ old, model none f = model r f :=
  ⟨some (branch f),by cases h : branch f <;> simp [old],rfl⟩
theorem unchanged (f : ChargeFacts) (v : Evidence) :
    (∃ r ∈ (none::old), model r f = v) ↔ (∃ r ∈ old, model r f = v) := by
  constructor
  · rintro ⟨r,h,e⟩
    rcases List.mem_cons.mp h with rfl | m
    · obtain ⟨s,a,b⟩ := eachFact f
      exact ⟨s,a,b.symm.trans e⟩
    · exact ⟨r,m,e⟩
  · rintro ⟨r,h,e⟩
    exact ⟨r,List.mem_cons_of_mem _ h,e⟩
theorem matrix :
    Fee.D Fee.witness ∧ Fee.D uncertain ∧
    model (some .strict) Fee.witness = .yes ∧ model (some .strict) uncertain = .unknown ∧
    model (some .existingTerm) Fee.witness = .no ∧ model (some .existingTerm) uncertain = .no ∧
    model none Fee.witness = .no ∧ model none uncertain = .unknown :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem pair : distinguishes model none old [Fee.witness,uncertain] := by
  intro r hr
  simp only [old,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨Fee.witness, by simp, by decide⟩
  · exact ⟨uncertain, by simp, by decide⟩
theorem noOne (f : ChargeFacts) : ¬distinguishes model none old [f] := by
  intro h
  obtain ⟨r,m,e⟩ := eachFact f
  obtain ⟨q,a,b⟩ := h r m
  rw [List.mem_singleton.mp a] at b
  exact b e
theorem noConsistentReading : ¬ ∃ s ∈ old, agrees model Fee.D none s := by
  apply (finitePanel model Fee.D none old).mpr
  refine ⟨[Fee.witness,uncertain],by decide,?_,pair⟩
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl <;> rfl
end Fee16

#print axioms Fee16.eachFact
#print axioms Fee16.unchanged
#print axioms Fee16.matrix
#print axioms Fee16.pair
#print axioms Fee16.noOne
#print axioms Fee16.noConsistentReading
