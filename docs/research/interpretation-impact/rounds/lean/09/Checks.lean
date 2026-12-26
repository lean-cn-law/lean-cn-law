namespace Checks
open CnLaw.Semantics.CriminalLaw CnLaw.Semantics.WorkInjuryFortyEightHours
open CnLaw.Semantics.LaborNoncompete CnLaw.Semantics.FoodSafetyTenfold
open Object

-- This is a gate-passing test input to the amount subproblem only.
-- 'link' covers any role with the same established gate and amount.
def knownTrigger (p : Nat) : FoodSafetyCase := ⟨.seller,true,true,false,.tenfoldPrice,some p,none⟩
def amount (p : Nat) := increasedCompensationFen (knownTrigger p)
theorem gatedAmount (p : Nat) : amount p = some (Amount.payment p) := by rfl
theorem amounts :
    amount (1116000+1093700) = some 22097000 ∧ amount (368000+700000) = some 10680000 ∧
    amount 51600 = some 516000 ∧ amount (51600+63600+113400+189000) = some 4176000 ∧
    amount 400 = some 100000 := by decide
theorem undecidedReason :
    increasedCompensationFen {(knownTrigger 400) with priceFen := none} = none ∧
    increasedCompensationFen {(knownTrigger 400) with sellerKnowinglyOperated := false} = none ∧
    punitiveTriggered {(knownTrigger 400) with priceFen := none} ≠
      punitiveTriggered {(knownTrigger 400) with sellerKnowinglyOperated := false} := by decide
def inside (xs : List Nat) (m : Nat) : Option Bool :=
  (art69FixedTermRange xs).map fun a => decide (a.lowerMonths ≤ m ∧ m ≤ a.upperMonths)
theorem membership :
    inside [144,84] 180 = some true ∧ inside [126,144] 168 = some true ∧ inside [168,60] 192 = some true ∧
    inside [144,84] 150 = some true ∧ inside [168,60] 150 = some false := by decide

def outcome (m : Option Nat) := deemedSuddenIllness .suddenIllness ⟨true,true,m⟩
theorem noneMeansOngoingInModel :
    outcome none = false ∧ outcome (some 2320) = true ∧ outcome (some 3288) = false := by decide
def unchanged (a : First) (b : Second) := a == effect a b
def tokenSame (a : First) (b : Second) := firstToken a == secondToken b
theorem procedural :
    unchanged .annulAct .setAsideAndReject = false ∧ tokenSame .annulAct .setAsideAndReject = true ∧
    unchanged .annulAct .affirm = true ∧ tokenSame .annulAct .affirm = false ∧
    unchanged .rejectSuit .affirm = true ∧ tokenSame .rejectSuit .affirm = true := by decide

def eventCode (b : Bool) := b.toNat
def paid (p : Nat) : String :=
  match amount p with | none => "?" | some n => toString n
def termCode (xs : List Nat) (n : Nat) : String :=
  match art69FixedTermRange xs with
  | none => "?"
  | some r => s!"{r.lowerMonths}/{r.upperMonths}/{eventCode (decide (r.lowerMonths ≤ n ∧ n ≤ r.upperMonths))}"
def commuteCode (f : Bool) := eventCode (recognizedCommuteAccident .commuteAccident
  ⟨.homeDormitory,true,true,true,f⟩)
def labourControls : Nat := Id.run do
  let mut count := 0
  for x in [:16] do
    for v in [false,true] do
      let c : Clause := ⟨24,⟨x.testBit 0,x.testBit 1⟩,⟨x.testBit 2,x.testBit 3⟩⟩
      if support c ⟨false,false⟩ v == .noConclusion then count := count + 1
  return count

#eval show IO Unit from do
  IO.println s!"F1 amount_fen {paid (1116000+1093700)}"
  IO.println s!"F2 amount_fen {paid (368000+700000)}"
  IO.println s!"F3 scope_control {paid 51600}/{paid (51600+63600+113400+189000)}"
  IO.println s!"F4 amount_fen {paid 400}"
  IO.println s!"C1 range_months {termCode [144,84] 180}"
  IO.println s!"C2 range_months {termCode [126,144] 168}"
  IO.println s!"C3 range_months {termCode [168,60] 192}"
  IO.println s!"C4 hypothetical_only {termCode [60,60,60,60,60,60,59] 300}/{termCode [60,60,60,60,60,60,60] 300}"
  IO.println s!"W1 conditional_cut {eventCode (Window.diff 0)}/{eventCode (Window.diff 407)}/{eventCode (Window.diff 408)}/{eventCode (Window.diff 1560)}"
  IO.println s!"W2 unresolved {commuteCode false}/{commuteCode true}"
  -- W3 is a deliberately invalid forced fit, not a reconstruction.
  IO.println s!"W3 outside_context {commuteCode true}"
  IO.println s!"W4 conditional_comparison {commuteCode true}/{commuteCode false}"
  for label in ["L1","L2","L3"] do
    IO.println s!"{label} wrong_request_control {labourControls}"
  for (label,a,b) in [("P1",First.annulAct,Second.setAsideAndReject),("P2",.annulAct,.setAsideAndReject),
      ("P3",.annulAct,.affirm),("P4",.rejectSuit,.affirm)] do
    IO.println s!"{label} token_vs_target {eventCode (tokenSame a b)}/{eventCode (unchanged a b)}"
end Checks

#print axioms Checks.gatedAmount
#print axioms Checks.amounts
#print axioms Checks.undecidedReason
#print axioms Checks.membership
#print axioms Checks.noneMeansOngoingInModel
#print axioms Checks.procedural
