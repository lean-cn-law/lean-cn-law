import CnLaw.Semantics.CivilCommercial.ConsumerProtection.OnlineReturns
import CnLaw.Semantics.Procedural.CivilProcedure.OnlineAuctionDeposit

/-! Frozen internal checks. No external text or court decisions used. -/
namespace Internal61
open CnLaw.Semantics
open OnlineReturns

def claim (p : Product) (b : Option Bool) (x : Confirmation) (c : Condition) (t : Timing) :=
  returnClaim (scope p b x) c t

theorem plain : claim .ordinary (some false) .absent .intact .timely = .eligible := rfl
theorem choice : claim .natureException (some false) .explicitPerOrder .intact .timely = .outsideRule ∧
    claim .natureException (some false) .defaultSelected .intact .timely = .eligible ∧
    claim .natureException (some false) .unknown .intact .timely = .investigate := by decide
theorem promise : claim .custom (some true) .absent .intact .timely = .eligible ∧
    claim .custom (some false) .absent .intact .timely = .outsideRule := by decide
theorem unknown_condition : claim .ordinary (some false) .absent .disputed .timely = .investigate := rfl
theorem carried (p : Product) (x : Confirmation) :
    claim p (some true) x .intact .timely = .eligible := by
  unfold claim
  rw [express_promise]
  rfl
theorem closing : timing 100 107 (some 107) (some true) = .late ∧
    timing 100 107 (some 107) (some false) = .timely ∧
    timing 100 108 none (some false) = .unknown := by decide
theorem delivered : refundForShipment .covered .intact ⟨100,102,105,107⟩
    (some 107) (some 114) 8800 108 none = some ⟨8800,.consumer,.timely⟩ := by decide

open OnlineAuctionDeposit
theorem bid : assessDeposit (some 100000000) 10000000 .ordinary = .pay 10000000 ∧
    assessDeposit (some 100000000) 10000000 (.enforcementApplicant (some 9999999)) = .pay 1 ∧
    assessDeposit (some 100000000) 10000000 (.enforcementApplicant (some 10000000)) = .mayProceedWithoutDeposit ∧
    assessDeposit (some 100000000) 10000000 (.enforcementApplicant none) = .pendingClaim := by decide
theorem boundaries : validDeposit 100 4 = false ∧ validDeposit 100 5 = true ∧
    validDeposit 100 20 = true ∧ validDeposit 100 21 = false := by decide
theorem generalPayment (p d n z : Nat) :
    assessDeposit (some p) d (.enforcementApplicant (some n)) = .pay z ↔
      (0 < p ∧ 5*p ≤ 100*d ∧ 100*d ≤ 20*p) ∧ n < d ∧ z = d-n := by
  rw [applicant_pays_difference_iff, validDeposit_iff]
end Internal61
