namespace Receipt33
open CnLaw.Interpretation CnLaw.Examples.GuidingCases Bridge33
variable {C W : Type}
def At (xs : List (Candidate C)) (d : Nat) (f : C) (c : Candidate C) :=
  c ∈ xs ∧ c.eligibleAt d f
def Exclusion (W : Type) (D P : W → Prop) := (∃ w, D w) ∧ ¬∃ w, D w ∧ P w
theorem externalDenial (xs : List (Candidate C)) (d : Nat) (f : C)
    (D P : W → Prop)
    (represented : ∀ w, D w → ∃ c, At xs d f c ∧ (P w → c.holds f))
    (inhabited : ∃ w, D w) (verified : ConclusionAt xs d f False) : Exclusion W D P := by
  refine ⟨inhabited,?_⟩
  rintro ⟨w,ok,p⟩
  obtain ⟨c,⟨m,e⟩,h⟩ := represented w ok
  exact (verified.2 c m e).mp (h p)
theorem internalDenial (xs : List (Candidate C)) (d : Nat) (f : C)
    (D P : W → Prop)
    (sound : ∀ c, At xs d f c → ∃ w, D w ∧ (c.holds f → P w))
    (nonempty : ∃ c, At xs d f c) (verified : Exclusion W D P) : ConclusionAt xs d f False := by
  rw [excludedAnswer]
  refine ⟨nonempty,?_⟩
  rintro ⟨c,m,e,h⟩
  obtain ⟨w,ok,k⟩ := sound c ⟨m,e⟩
  exact verified.2 ⟨w,ok,k h⟩
theorem sameLabelCannot (f : Route189 → Prop) :
    ¬∀ x, f (route189 x) ↔ ∃ y, extension x y ∧ route189 y = .mayConsiderBenefit := by
  intro h
  obtain ⟨a,b,x,y,u,v⟩ := missingNotEnough
  have t := (h a).mpr ((possible189 a).mpr u)
  rw [x,←y] at t
  exact v ((possible189 b).mp ((h b).mp t))
def ok (x : Option Bool) (b : Bool) := x == none || x == some b
def canEnter (x : Stream189) :=
  ok x.activeExclusive true && ok x.similarElsewhere true && ok x.consent false &&
  ok x.reductionRequested true && ok x.lossHardToDetermine true && ok x.benefitEstablished true
theorem bitExact (x : Stream189) : canEnter x = true ↔
    ∃ y, extension x y ∧ route189 y = .mayConsiderBenefit := by
  rw [possible189]
  simp [canEnter,ok,extension,comp,sample189,and_assoc]
def summary (x : Stream189) :=
  if route189 x == .mayConsiderBenefit then "R" else if canEnter x then "U" else "D"
theorem ready (x : Stream189) : summary x = "R" ↔ x = sample189 := by
  by_cases e : route189 x = .mayConsiderBenefit
  · exact iff_of_true (by simp [summary,e]) ((forcedProfile x).mp e)
  · have ne := mt (forcedProfile x).mpr e
    cases t : canEnter x <;> simp [summary,e,ne,t]
theorem blocked (x : Stream189) : summary x = "D" ↔
    ¬∃ y, extension x y ∧ route189 y = .mayConsiderBenefit := by
  rw [←bitExact]
  by_cases e : route189 x = .mayConsiderBenefit
  · have good := (bitExact x).mpr ⟨x,by simp [extension,comp],e⟩
    simp [summary,e,good]
  · cases t : canEnter x <;> simp [summary,e,t]
theorem live (x : Stream189) : summary x = "U" ↔ x ≠ sample189 ∧
    ∃ y, extension x y ∧ route189 y = .mayConsiderBenefit := by
  rw [←bitExact]
  change _ ↔ (¬x = sample189) ∧ _
  rw [←forcedProfile x]
  by_cases e : route189 x = .mayConsiderBenefit <;>
    cases t : canEnter x <;> simp [summary,e,t]
theorem evidenceSplit :
    let a := {sample189 with benefitEstablished := none}
    let b := {sample189 with benefitEstablished := some false}
    route189 a = route189 b ∧ summary a = "U" ∧ summary b = "D" := by decide
def os : List (Option Bool) := [none,some false,some true]
def inputs := os.flatMap fun a => os.flatMap fun b => os.flatMap fun c =>
  os.flatMap fun d => os.flatMap fun e => os.map fun f => Stream189.mk a b c d e f
#eval "states:" ++ String.join (inputs.map summary)
end Receipt33

#print axioms Receipt33.externalDenial
#print axioms Receipt33.internalDenial
#print axioms Receipt33.sameLabelCannot
#print axioms Receipt33.bitExact
#print axioms Receipt33.ready
#print axioms Receipt33.blocked
#print axioms Receipt33.live
#print axioms Receipt33.evidenceSplit
