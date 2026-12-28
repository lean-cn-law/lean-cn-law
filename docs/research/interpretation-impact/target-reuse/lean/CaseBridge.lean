import Bounds
import RoleResidual

namespace CaseBridge
open Precheck CnLaw.Semantics.FoodSafetyTenfold

-- The grouping unit and the assessed base have to be established externally.
-- Neither the number of receipts nor the number of defendants settles them.
def extra (actor aware : Bool) (price : Nat) :=
  increasedCompensationFen (food true actor aware false (some price))

theorem conditional_amount (actor aware : Bool) (price : Nat)
    (trigger : actor = true ∨ aware = true) :
    extra actor aware price = some (10 * max price 10000) := by
  have eq : extra actor aware price = amount price := by
    cases actor <;> cases aware <;> first | rfl | simp at trigger
  exact eq.trans (base_value price)

theorem same_money (a b c d : Bool) (x y : Nat)
    (first : a = true ∨ b = true) (next : c = true ∨ d = true) :
    extra a b x = extra c d y ↔ x = y ∨ (x ≤ 10000 ∧ y ≤ 10000) := by
  rw [conditional_amount a b x first, conditional_amount c d y next,Option.some.injEq]
  omega

def separate (a k : Bool) (n p : Nat) := (extra a k p).map (fun r => n * r)
theorem grouping (a k : Bool) (n p : Nat) (right : a = true ∨ k = true) (many : 1 < n) :
    separate a k n p = extra a k (n*p) ↔ 10000 ≤ p := by
  unfold separate
  rw [conditional_amount a k p right,conditional_amount a k (n*p) right]
  change some (n * (10 * max p 10000)) = some (10 * max (n*p) 10000) ↔ _
  rw [Option.some.injEq,Nat.mul_left_comm n 10]
  by_cases h : 10000 ≤ p
  · have m : 10000 ≤ n * p := Nat.le_trans h (by
      simpa using Nat.mul_le_mul_right p (show 1 ≤ n by omega))
    rw [Nat.max_eq_left h,Nat.max_eq_left m]
    exact iff_of_true rfl h
  · rw [Nat.max_eq_right (by omega : p ≤ 10000)]
    have pn := Nat.mul_lt_mul_of_pos_left (show p < 10000 by omega) (show 0 < n by omega)
    have nn := Nat.mul_lt_mul_of_pos_right many (by decide : 0 < 10000)
    omega

-- Same numeric value, but no licence to substitute source, person, or ruling.
theorem separate_admission {W V : Type} (D : W → Prop) (x : V)
    (same : W → V) (p : Prop) (q : ∀ w, D w → x = same w) :
    Safe46.Clear (I:=Unit) ⟨fun _ => x,fun w _ => same w,fun _ => p⟩ D () ↔
      Safe46.Live D ∧ p :=
  ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,q⟩⟩

open CnLaw.Semantics.ThirdPartyWorkInjury

theorem different_ground (third : Bool) (h : CivilHistory) (i : BenefitItem) :
    reviewPaymentRefusal third false h i = .outsideParagraph :=
  (payment_refusal_outside_iff _ _ _ _).mpr (fun e => Bool.false_ne_true e.2)

-- A document labelled "entitlement" alone cannot stand for an actual payment.
theorem bill_is_not_receipt (bill award : Nat) (ok : award ≤ bill) (prior : Option Bool) :
    reviewPaymentRefusal true true ⟨some true,prior⟩ (.medical bill none) ≠
    reviewPaymentRefusal true true ⟨some true,prior⟩ (.medical bill (some award)) := by
  rw [(medical_exception_exact prior bill award ok).1]
  simp [reviewPaymentRefusal]

end CaseBridge
