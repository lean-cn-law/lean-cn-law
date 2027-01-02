import Basis60
namespace Quorum60
-- Synthetic two-threshold example. Conditions are evaluated over their own denominators.
def ok (num1 den1 num2 den2 n p y : Nat) :=
  num1*n ≤ den1*p ∧ num2*p ≤ den2*y
theorem product (a b c d n p y : Nat) (pass : ok a b c d n p y) :
    a*n*c ≤ b*(d*y) :=
  calc
    _ ≤ b*p*c := Nat.mul_le_mul_right _ pass.1
    _ = b*(c*p) := by rw [Nat.mul_assoc,Nat.mul_comm p c]
    _ ≤ b*(d*y) := Nat.mul_le_mul_left _ pass.2
def passes (s : Nat) (p : Nat) := ok 3 4 2 3 (4*s) p (2*s)
theorem sharp (s p : Nat) : passes s p ↔ p = 3*s := by unfold passes ok; omega
theorem bothSides (s : Nat) (pos : 0 < s) :
    3*(4*s)*2 ≤ 4*(3*(2*s)) ∧
    ¬passes s (2*s) ∧ passes s (3*s) ∧ ¬passes s (4*s) := by
  have yes := (sharp s (3*s)).mpr rfl
  exact ⟨product 3 4 2 3 (4*s) (3*s) (2*s) yes,by rw [sharp];omega,
    yes,by rw [sharp];omega⟩
theorem insufficient (s : Nat) (pos : 0 < s) :
    ¬∃ f : Nat → Nat → Prop, ∀ p, 2*s ≤ p → p ≤ 4*s → (f (4*s) (2*s) ↔ passes s p) := by
  rintro ⟨f,h⟩
  have yes := (h (3*s) (by omega) (by omega)).mpr ((sharp _ _).mpr rfl)
  exact (bothSides s pos).2.1 ((h (2*s) (by omega) (by omega)).mp yes)
-- Best possible classification if some attendance values remain feasible.
theorem completion (s : Nat) (feasible : Nat → Prop) :
    ((∃ p, feasible p ∧ passes s p) ↔ feasible (3*s)) ∧
    ((∃ p, feasible p ∧ ¬passes s p) ↔ ∃ p, feasible p ∧ p ≠ 3*s) := by
  simp [sharp]
end Quorum60

#print axioms Quorum60.product
#print axioms Quorum60.sharp
#print axioms Quorum60.bothSides
#print axioms Quorum60.insufficient
#print axioms Quorum60.completion
