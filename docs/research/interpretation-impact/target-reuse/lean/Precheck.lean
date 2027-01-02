import AgeBridge
import CnLaw.Semantics.CivilCommercial.ConsumerProtection.FoodSafetyTenfold

namespace Precheck
open CnLaw.Semantics.CriminalApplicability ImpactAge
-- Fresh is not a parameter. Old is tied to the actual anchor in the theorem.
def window (y : Nat) (f : AgeFacts) : Bool :=
  decide (12 ≤ y ∧ y < 14) && exceptionalAtTwelve f
def ageSame (old stop g h : Bool) :=
  if old then if stop then !g else g == h else true

theorem window_iff (y : Nat) (f : AgeFacts) :
    window y f = true ↔ before y f ≠ after y f := by
  rw [band]
  simp [window,and_assoc]

theorem age_gate (g h : Bool) (y : Nat) (f : AgeFacts) :
    ageSame (before y f) (window y f) g h = true ↔
      via19 g (before y f) = direct19 y f h := by
  rw [(endpoints y f h false).1]
  unfold via19
  have t := window_iff y f
  have k := direction y f
  cases a : before y f <;> cases b : after y f <;> cases c : window y f <;>
    simp [a,b,c] at t k <;> cases g <;> cases h <;> decide

open CnLaw.Semantics.FoodSafetyTenfold
def food (unsafeFood production knows exceptionBit : Bool) (base : Option Nat := none) :
    FoodSafetyCase :=
  ⟨if production then .producer else .seller,unsafeFood,knows,exceptionBit,.tenfoldPrice,base,none⟩

def fires (n p k x : Bool) := punitiveTriggered (food n p k x)
def branches (n p k x : Bool) :=
  (p && fires n p k x, !p && fires n p k x)
def foodSame (joint n p q k x : Bool) :=
  (p == q) || !n || x || (!joint && k)

theorem role_scalar (n p q k x : Bool) : foodSame false n p q k x = true ↔
    fires n p k x = fires n q k x := by
  cases n <;> cases p <;> cases q <;> cases k <;> cases x <;> decide

theorem role_joint (n p q k x : Bool) : foodSame true n p q k x = true ↔
    branches n p k x = branches n q k x := by
  cases n <;> cases p <;> cases q <;> cases k <;> cases x <;> decide

theorem scalar_loses_role :
    fires true true true false = fires true false true false ∧
    branches true true true false ≠ branches true false true false := by decide

-- Monetary consequences may be invariant even when the approved base changes.
def amount (p : Nat) := increasedCompensationFen (food true true false false (some p))
theorem base_value (p : Nat) : amount p = some (10 * max p 10000) := by
  let c := food true true false false (some p)
  by_cases h : p ≥ 10000
  · rw [Nat.max_eq_left h]
    exact (art148_tenfold_at_least_100_yuan_no_floor_topup c p rfl rfl rfl h).2
  · rw [Nat.max_eq_right (by omega : p ≤ 10000)]
    exact (art148_tenfold_below_100_yuan_hits_floor c p rfl rfl rfl (by omega)).1

theorem amount_same (a b : Nat) : amount a = amount b ↔
    a = b ∨ (a ≤ 10000 ∧ b ≤ 10000) := by
  rw [base_value,base_value,Option.some.injEq]
  omega

theorem hidden_base :
    increasedCompensationFen (food true true false false none) = none ∧
    increasedCompensationFen (food false true false false none) = none ∧
    fires true true false false ≠ fires false true false false ∧
    amount 9999 = amount 10000 ∧ amount 10000 ≠ amount 10001 := by decide

end Precheck
