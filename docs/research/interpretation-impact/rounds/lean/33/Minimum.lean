namespace Minimum33
open CnLaw.Examples.GuidingCases Receipt33
def tailOK (x : Stream189) :=
  ok x.reductionRequested true && ok x.lossHardToDetermine true && ok x.benefitEstablished true
def fused (r : Route189) (tailBit : Bool) :=
  if r == .mayConsiderBenefit then "R"
  else if r == .outside || !tailBit then "D" else "U"
theorem outside (x : Stream189) :
    (route189 x == .outside) =
      !(ok x.activeExclusive true && ok x.similarElsewhere true && ok x.consent false) := by
  rcases x with ⟨a,b,c,d,e,f⟩
  rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> rcases c with _|(_|_) <;>
    first | rfl | skip
  rcases d with _|(_|_) <;> rcases e with _|(_|_) <;>
    rcases f with _|(_|_) <;> rfl
theorem recover (x : Stream189) : summary x = fused (route189 x) (tailOK x) := by
  unfold summary fused
  rw [outside]
  have h : canEnter x = ((ok x.activeExclusive true && ok x.similarElsewhere true &&
      ok x.consent false) && tailOK x) := by simp [canEnter,tailOK,Bool.and_assoc]
  rw [h]
  cases (ok x.activeExclusive true && ok x.similarElsewhere true && ok x.consent false) <;>
    cases tailOK x <;> rfl
def raw (x : Stream189) : Nat → Option Bool
  | 0 => x.activeExclusive
  | 1 => x.similarElsewhere
  | 2 => x.consent
  | 3 => x.reductionRequested
  | 4 => x.lossHardToDetermine
  | 5 => x.benefitEstablished
  | _ => none
def determines (S : Nat → Prop) :=
  ∀ x y, route189 x = route189 y → (∀ i, S i → raw x i = raw y i) → summary x = summary y
def z : Stream189 := ⟨none,none,none,none,none,none⟩
def u : Stream189 := { z with reductionRequested := some false }
def v : Stream189 := { z with lossHardToDetermine := some false }
def w : Stream189 := { z with benefitEstablished := some false }
theorem mustKeep (S : Nat → Prop) (h : determines S) :
    S 3 ∧ S 4 ∧ S 5 := by
  refine ⟨Classical.byContradiction fun n => ?_, Classical.byContradiction fun n => ?_,
    Classical.byContradiction fun n => ?_⟩
  · have t := h z u rfl (fun i m => by
      have ne : i ≠ 3 := fun e => n (e ▸ m)
      unfold raw
      split <;> first | rfl | contradiction)
    exact (by decide : summary z ≠ summary u) t
  · have t := h z v rfl (fun i m => by
      have ne : i ≠ 4 := fun e => n (e ▸ m)
      unfold raw
      split <;> first | rfl | contradiction)
    exact (by decide : summary z ≠ summary v) t
  · have t := h z w rfl (fun i m => by
      have ne : i ≠ 5 := fun e => n (e ▸ m)
      unfold raw
      split <;> first | rfl | contradiction)
    exact (by decide : summary z ≠ summary w) t
theorem minimum (S : Nat → Prop) :
    determines S ↔ S 3 ∧ S 4 ∧ S 5 := by
  refine ⟨mustKeep S,?_⟩
  rintro ⟨a,b,c⟩ x y eq h
  have p : x.reductionRequested = y.reductionRequested := h 3 a
  have q : x.lossHardToDetermine = y.lossHardToDetermine := h 4 b
  have r : x.benefitEstablished = y.benefitEstablished := h 5 c
  rw [recover,recover y,eq]
  simp [tailOK,p,q,r]
end Minimum33

#print axioms Minimum33.outside
#print axioms Minimum33.recover
#print axioms Minimum33.mustKeep
#print axioms Minimum33.minimum
