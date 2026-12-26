import Internal61
import Business61
import Local61
/-! An upstream question and a new question can have different sufficient inputs. -/
namespace Cases61
open CnLaw.Semantics OnlineReturns OnlineAuctionDeposit Business61 Kernel61

structure CompleteReturn where
  signed : Nat
  notified : Nat
  dispatched : Nat
  received : Nat
  lastNotice : Nat
  lastRefund : Nat
  price : Nat
  paidOn : Nat
  got : Bool
  kept : Bool

def sample (k : Bool) : CompleteReturn := ⟨100,102,105,107,107,114,8800,108,true,k⟩
def args (w : CompleteReturn) :=
  (w.signed,w.notified,w.dispatched,w.received,w.lastNotice,w.lastRefund,w.price,w.paidOn)
def upstream (w : CompleteReturn) :=
  refundForShipment .covered .intact ⟨w.signed,w.notified,w.dispatched,w.received⟩
    (some w.lastNotice) (some w.lastRefund) w.price w.paidOn none
def retention (w : CompleteReturn) :=
  answer returnPair (ret w.got true w.kept true) 2

theorem upstream_identical (k : Bool) :
    upstream (sample k) = some ⟨8800,.consumer,.timely⟩ := Internal61.delivered
theorem reaches_seller (k : Bool) :
    (sample k).notified ≤ (sample k).dispatched ∧ (sample k).dispatched ≤ (sample k).received :=
  shipment_sequence _ _ _ _ _ _ _ _ _ _ _ (upstream_identical k)
theorem retained (k : Bool) : retention (sample k) = k := by
  cases k <;> decide

/-- Quantifies over all three downstream projections of the old observations, including
an arbitrarily powerful evaluator. An independent source reader is not such a projection. -/
theorem witness {P T R : Type} (p : (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) → P)
    (t : Option Refund → T) (r : (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) → Option Refund → R) :
    ¬ ∃ d : Option Refund → P → T → R → Bool, ∀ k,
      d (upstream (sample k)) (p (args (sample k))) (t (upstream (sample k)))
        (r (args (sample k)) (upstream (sample k))) = retention (sample k) := by
  apply Master61.four (fun k => upstream (sample k)) (fun k => p (args (sample k)))
    (fun k => t (upstream (sample k))) (fun k => r (args (sample k)) (upstream (sample k)))
    (fun k => retention (sample k)) (x:=true) (z:=false) rfl rfl rfl rfl
  change retention (sample true) ≠ retention (sample false)
  rw [retained,retained]
  decide

/-- One additional bit suffices on this two-world contrast. -/
theorem recover (k : Bool) : (sample k).kept = retention (sample k) := (retained k).symm

/-- The different protocol question does not change the stipulated upstream result. -/
structure SaleView where
  confirmed : Bool
  inMandatoryFlow : Bool

def confirmationOnOrder (p : SaleView) : Confirmation :=
  if p.confirmed then .explicitPerOrder else .absent
def setting (mandatoryPage salient perOrder : Bool) := mandatoryPage && salient && perOrder

def oldScope (p : SaleView) := scope .natureException (some false) (confirmationOnOrder p)
def settingOnOrder (p : SaleView) := setting p.inMandatoryFlow true true
def orderOne : SaleView := ⟨true,true⟩
def orderTwo : SaleView := ⟨true,false⟩

theorem observed_setting (p : SaleView) (ch : p.confirmed = true) :
    oldScope p = .excluded ∧ settingOnOrder p = p.inMandatoryFlow := by
  simp [oldScope,confirmationOnOrder,ch,scope,settingOnOrder,setting]

theorem setting_pair :
    orderOne.confirmed = true ∧ orderTwo.confirmed = true ∧
    oldScope orderOne = .excluded ∧ oldScope orderTwo = .excluded ∧
    settingOnOrder orderOne = true ∧ settingOnOrder orderTwo = false := by decide

/-- A fixed ordinary deposit assessment remains outside the confirmation and ban questions. -/
def deposit := assessDeposit (some 100000000) 10000000 .ordinary
theorem outside :
    deposit = .pay 10000000 ∧
    answer confirmedPayment (bid false false false false true false false) 7 = false ∧
    answer confirmedPayment (bid false false false false true true false) 7 = true ∧
    answer confirmedPayment (bid false false false false true false true) 7 = true := by
  exact ⟨Internal61.bid.1,by decide⟩

theorem lost_status : possible none false ∧ possible none true ∧
    ¬ possible (some false) true ∧ ¬ possible (some true) false :=
  ⟨unknown_both.1,unknown_both.2,by simp [resolved]⟩
end Cases61
