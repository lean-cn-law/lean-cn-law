import Partial61
import Envelope61
/-! Safe conditional reuse. Compare ALL inputs to a licence, never only its cue sequence. -/
namespace Guard61
open Master61 Cases61 Partial61 Business61 Kernel61
variable {W K Y : Type}
def useIfSame [DecidableEq K] (key : W → K) (answer : W → Y) (old current : W) : Option Y :=
  if key old = key current then some (answer old) else none

theorem reuse_iff [DecidableEq K] (D : W → Prop) (key : W → K) (ref : W → Y) :
    (∀ x y z, D x → D y → useIfSame key ref x y = some z → z = ref y) ↔
    ∀ x y, D x → D y → key x = key y → ref x = ref y := by
  constructor
  · intro reuse x y a b h
    exact reuse x y _ a b (by simp [useIfSame,h])
  · intro h x y z a b m
    by_cases same : key x = key y
    · have eq : ref x = z := by simpa [useIfSame,same] using m
      exact eq.symm.trans (h x y a b same)
    · simp [useIfSame,same] at m

/-- Two independent confirmation flags on a specified paid path. -/
def confirmation (paid court platform : Bool) :=
  answer confirmedPayment (bid false false false false paid court platform) 7

theorem payment_redundant (p c t : Bool) (coherent : (c || t) = true → p = true) :
    confirmation p c t = (c || t) := by
  rw [confirmation,qualified_limb]
  cases p <;> cases c <;> cases t <;> simp_all

theorem payment_necessary_without_bridge :
    confirmation false true false = false ∧ confirmation true true false = true := by decide

/-- Bind the confined monetary question and the additional relation to the same row. -/
structure Auction where
  start : Nat
  guarantee : Nat
  linked : Bool

open CnLaw.Semantics.OnlineAuctionDeposit
def old (x : Auction) := assessDeposit (some x.start) x.guarantee .ordinary
def row (l : Bool) : Auction := ⟨100000000,10000000,l⟩
def joint (x : Auction) := (old x,relation x.linked)

theorem same_money (l : Bool) :
    joint (row l) = (.pay 10000000,l,l,false) :=
  by simp only [joint,old,row,Internal61.bid.1,joint_target]

/-- A single-bit-change check has no power over a correlated two-bit domain. -/
def diagonal (x : Bool × Bool) := x.1 = x.2
def neighbor (x y : Bool × Bool) :=
  (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.1 ≠ y.1 ∧ x.2 = y.2)
theorem block :
    (∀ x y, diagonal x → diagonal y → neighbor x y → x.1 = y.1) ∧
    ∃ x y, diagonal x ∧ diagonal y ∧ x.1 ≠ y.1 := by
  refine ⟨?_,(false,false),(true,true),rfl,rfl,by decide⟩
  intro x y a b h
  exact h.elim And.left (fun m => a.trans (m.2.trans b.symm))

/-- The order page on which a customer acted is part of the newly requested observation. -/
theorem order_swap_fails :
    oldScope orderOne = oldScope orderTwo ∧
    settingOnOrder orderOne ≠ settingOnOrder orderTwo ∧
    ¬ ∃ decode : CnLaw.Semantics.OnlineReturns.Scope → Bool,
      ∀ p : SaleView, p.confirmed = true → decode (oldScope p) = settingOnOrder p := by
  have eq : oldScope orderOne = oldScope orderTwo := by decide
  have ne : settingOnOrder orderOne ≠ settingOnOrder orderTwo := by decide
  refine ⟨eq,ne,?_⟩
  rintro ⟨decode,h⟩
  apply ne
  exact (h orderOne rfl).symm.trans ((congrArg decode eq).trans (h orderTwo rfl))
end Guard61
