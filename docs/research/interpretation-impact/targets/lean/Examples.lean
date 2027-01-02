import Audit
import Models

namespace ModelsTest
open CnLaw.Semantics
open FoodSafetyTenfold LaborNoncompete CriminalLaw WorkInjuryFortyEightHours

/-- Controlled seller branch. Other remedies and versions are not inferred. -/
def sale (p : Nat) : FoodSafetyCase :=
  ⟨.seller,true,true,false,.tenfoldPrice,some p,none⟩

theorem amount_exact (p : Nat) :
    increasedCompensationFen (sale p) = some (10 * max p 10000) := by
  simp [increasedCompensationFen,rawPunitiveFen,punitiveTriggered,sale,minPunitiveFloorFen]
  omega

theorem amount_iff (p q : Nat) :
    increasedCompensationFen (sale p) = increasedCompensationFen (sale q) ↔
      max p 10000 = max q 10000 := by
  rw [amount_exact,amount_exact,Option.some.injEq]
  omega

/-- Non-injective raw price summaries can be perfectly adequate below the floor. -/
theorem plateau (p q : Nat) (hp : p ≤ 10000) (hq : q ≤ 10000) :
    increasedCompensationFen (sale p) = increasedCompensationFen (sale q) := by
  exact (amount_iff p q).mpr (by omega)

theorem boundary :
    punitiveTriggered (sale 10000) = punitiveTriggered (sale 10001) ∧
    increasedCompensationFen (sale 10000) ≠ increasedCompensationFen (sale 10001) := by
  decide

/-- Amount without trigger also loses information if the price is unknown. -/
theorem none_loss :
    let a := {sale 0 with priceFen := none}
    let b := {sale 0 with nonCompliantFood := false}
    increasedCompensationFen a = increasedCompensationFen b ∧
      punitiveTriggered a ≠ punitiveTriggered b := by decide

/-- Two reported orders, amounts expressed in fen. This is a projection experiment,
    not retrospective application of the current text to the older order. -/
def prices (x : Bool) : Nat := if x then 147560 else 25100
def orders (x : Bool) : Nat := if x then 1475600 else 251000
def foodKey (x : Bool) := punitiveTriggered (sale (prices x))

theorem food_projection :
    (∀ x, increasedCompensationFen (sale (prices x)) = some (orders x)) ∧
    ¬ Joint.Exact foodKey orders := by unfold Joint.Exact; decide

theorem no_requests (c : Clause) (b : Bool) :
    support c ⟨false,false⟩ b = .noConclusion := by
  simp [support]

/-- Two distinct public answers to "was a contractual penalty ordered?".
    Only the explicitly reported requests are projected; no exposure is inferred. -/
theorem labour_projection (cs : Bool → Clause) (ratios : Bool → Bool) :
    ¬ Joint.Exact (fun x => support (cs x) ⟨false,false⟩ (ratios x)) (fun x => x) := by
  intro h
  have he := h true false (by simp only [no_requests])
  cases he

theorem labour_in_scope :
    let c : Clause := ⟨12,⟨false,false⟩,⟨false,false⟩⟩
    support c ⟨true,false⟩ false = .nonEffect ∧ support c ⟨false,false⟩ false = .noConclusion := by
  decide

/-- Two ordinary terms summing to the same amount, different lower endpoints. -/
theorem sentence :
    art69FixedTermRange [120,120] = some ⟨120,240⟩ ∧
    art69FixedTermRange [90,150] = some ⟨150,240⟩ ∧
    art69FixedTermRange [150,90] = art69FixedTermRange [90,150] := by decide

/-- Four values of a modelling predicate, not a medical or legal finding. -/
def timing (t : Option Nat) := deemedSuddenIllness .suddenIllness ⟨true,true,t⟩
theorem missing_time :
    timing none = timing (some 2881) ∧
    timing (some 2880) ≠ timing (some 2881) ∧
    timing (some 1) = timing (some 2880) := by decide

/-- Finite minimum certificates executed by reduction in the kernel. -/
theorem two_external_orders :
    Audit.least foodKey (fun x a => decide (orders x = orders a))
        [false,true] [false,true] true = some [false,true] ∧
    Audit.least orders (fun x a => decide (orders x = orders a))
        [false,true] [false,true] 251000 = none := by decide

theorem triangle :
    Audit.least (fun _ : Fin 3 => ()) (fun x a => x != a)
        [0,1,2] [0,1,2] () = some [0,1,2] ∧
    Audit.least (fun _ : Fin 3 => ()) (fun x a => x != a)
        [0,1] [0,1,2] () = none := by decide

/-- Omission in the answer alphabet can create a false conflict. -/
theorem missing_answer :
    Audit.least (fun _ : Fin 3 => ()) (fun x a => x != a)
        [0,1] [0,1] () = some [0,1] ∧
    Audit.least (fun _ : Fin 3 => ()) (fun x a => x != a)
        [0,1] [0,1,2] () = none := by decide

end ModelsTest

#print axioms ModelsTest.amount_exact
#print axioms ModelsTest.amount_iff
#print axioms ModelsTest.plateau
#print axioms ModelsTest.boundary
#print axioms ModelsTest.none_loss
#print axioms ModelsTest.food_projection
#print axioms ModelsTest.no_requests
#print axioms ModelsTest.labour_projection
#print axioms ModelsTest.labour_in_scope
#print axioms ModelsTest.sentence
#print axioms ModelsTest.missing_time
#print axioms ModelsTest.two_external_orders
#print axioms ModelsTest.triangle
#print axioms ModelsTest.missing_answer
