import Bundles

namespace Safe46
variable {S I K : Type}

-- Same-key carry, for every subset of previously issued permissions.
-- keep s i represents a locally established right to reuse a technical result.
def Carry (keep : S → I → Prop) (s t : S) :=
  ∀ old : I → Prop, (∀ i, old i → keep s i) → ∀ i, old i → keep t i

theorem carry_iff (keep : S → I → Prop) (s t : S) :
    Carry keep s t ↔ ∀ i, keep s i → keep t i :=
  ⟨fun h => h _ (fun _ x => x), fun h _ sub i a => h i (sub i a)⟩

theorem key_iff (keep : S → I → Prop) (key : S → K) (step : S → S → Prop) :
    (∀ s t, step s t → key s = key t → Carry keep s t) ↔
    ∀ s t i, step s t → keep s i → ¬ keep t i → key s ≠ key t := by
  constructor
  · intro h s t i ok yes no eq
    exact no ((carry_iff keep s t).1 (h s t ok eq) i yes)
  · intro h s t ok eq
    apply (carry_iff keep s t).2
    exact fun i yes => Classical.byContradiction fun no => h s t i ok yes no eq

-- Revalidate only a guard at read time instead of requiring a finer static key.
theorem guarded_iff (keep guard : S → I → Prop) (key : S → K)
    (step : S → S → Prop) :
    (∀ s t i, step s t → key s = key t → keep s i → guard t i → keep t i) ↔
    ∀ t i, guard t i → (∃ s, step s t ∧ key s = key t ∧ keep s i) → keep t i := by
  constructor
  · rintro h t i g ⟨s,ok,eq,k⟩
    exact h s t i ok eq k g
  · exact fun h s t i ok eq k g => h t i g ⟨s,ok,eq,k⟩

-- Use a nonempty external domain and a constant true old/new answer.
def simple (active : Bool) : Ticket Unit Unit Bool :=
  ⟨fun _ => true, fun _ _ => true, fun _ => active = true⟩

theorem withdrawn :
    ¬ Carry (fun b => Clear (simple b) (fun _ => True)) true false := by
  intro h
  have wrong := (carry_iff _ _ _).1 h () ⟨⟨(),trivial⟩,rfl,fun _ _ => rfl⟩
  exact Bool.noConfusion wrong.2.1

-- The old and new values are coupled here. A single passing input is not a
-- certificate over an enlarged family of ages.
def threshold (cut age : Nat) : Bool := decide (cut ≤ age)

theorem threshold_diff (a b age : Nat) (le : a ≤ b) :
    threshold a age ≠ threshold b age ↔ a ≤ age ∧ age < b := by
  simp only [threshold]
  by_cases ha : a ≤ age <;> by_cases hb : b ≤ age <;>
    simp [ha,hb] <;> omega

theorem threshold_domain (a b : Nat) (le : a ≤ b) (D : Nat → Prop) :
    (∀ x, D x → threshold a x = threshold b x) ↔
    ¬ ∃ x, D x ∧ a ≤ x ∧ x < b := by
  constructor
  · rintro h ⟨x,d,p⟩
    exact (threshold_diff a b x le).2 p (h x d)
  · exact fun h x d => Classical.byContradiction fun n =>
      h ⟨x,d,(threshold_diff a b x le).1 n⟩

-- Under a single observation, each world changes only one coordinate.
-- A sound static policy must reopen both. Adaptive information can help.
def swapped : Ticket Bool Bool Bool :=
  ⟨fun _ => false, fun w i => decide (w = i), fun _ => True⟩
theorem union_needed :
    (∀ i, Need swapped (fun _ => True) i) ∧
    ∀ w i, Need swapped (fun x => x = w) i ↔ i = w := by
  constructor
  · intro i
    apply (counter_or_gate swapped _ _).2
    exact .inr (.inr ⟨i,trivial,by simp [swapped]⟩)
  · intro w i
    cases w <;> cases i <;> simp [Need,Clear,Live,swapped]

namespace Triangle
inductive Slot | x | y | z deriving DecidableEq, Repr
open Slot
def all : List Slot := [x,y,z]
def ticket : Ticket Unit Slot Bool :=
  ⟨fun _ => false, fun _ _ => true, fun _ => True⟩
def serves (j i : Slot) : Prop := j ≠ i
def share (j i : Slot) := if j = i then 0 else 1
theorem must (i : Slot) : Need ticket (fun _ => True) i := by
  intro h
  exact Bool.noConfusion (h.2.2 () trivial)
theorem cert : Lower (Need ticket (fun _ => True)) serves
    (fun _ => 1) all (fun _ => 1) share 2 := by
  constructor
  · decide
  · exact fun i _ => must i
  · intro j i h
    change j ≠ i at h
    simp [share,h]
  · intro j
    cases j <;> decide

theorem optimum :
    Correct ticket (fun _ => True) (Hit serves [x,y]) ∧
    ∀ jobs, Correct ticket (fun _ => True) (Hit serves jobs) →
      2 ≤ bill (fun _ => 1) jobs := by
  apply rounded_optimum ticket cert [x,y]
  · apply (service_iff ticket _ _ _).2
    intro i _
    cases i
    · exact ⟨y,by simp,by unfold serves; decide⟩
    · exact ⟨x,by simp,by unfold serves; decide⟩
    · exact ⟨x,by simp,by unfold serves; decide⟩
  · decide
end Triangle

end Safe46
