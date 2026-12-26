namespace Checks16
open CnLaw.Examples.GuidingCases Text16
open Phrase

-- Shared short-circuit compiler; every full fact valuation in the two interfaces.
def yieldQ : Phrase Bool := .exceptIf (.atom false) (.atom true)
theorem traffic (e : Encounter) :
    accept (fun i => if i then e.signal else true) yieldQ = stopDuty e := by
  cases e with
  | mk m s => cases m <;> cases s <;> rfl
def conjunction5 : Phrase Nat :=
  .both (.atom 0) (.both (.atom 1) (.both (.atom 2) (.both (.atom 3) (.atom 4))))
def exposure (s : Settlement) : Nat → Bool
  | 0 => s.scopedAgreement
  | 1 => s.releaseObtained
  | 2 => s.nonperformance
  | 3 => s.badFaithFound
  | _ => s.reductionRequested
theorem settlement (s : Settlement) :
    accept (exposure s) conjunction5 = fits166 s := by
  simp [accept,compile,run,conjunction5,exposure,fits166,Bool.and_assoc]
def gate : Phrase Nat := .exceptIf (.both (.atom 0) (.atom 1)) (.atom 2)
theorem exclusion (a b consent : Bool) :
    accept (fun n => if n = 0 then a else if n = 1 then b else consent) gate =
      (a && b && !consent) := by
  cases a <;> cases b <;> cases consent <;> rfl

theorem invitationChangesOnlyTrigger :
    stopDuty gc90 = true ∧ stopDuty {gc90 with signal := true} = false ∧
    assess90 none = none := by decide
theorem moneyLink :
    confirmed166 linked166 80000000 = some 80000000 ∧
    confirmed166 {linked166 with claimedFen := some 79999999} 80000000 = none ∧
    confirmed166 {linked166 with facts := {gc166 with badFaithFound := false}} 80000000 = none := by decide
theorem activity (b : Nat) (hb : 0 < b) :
    range42 .ordinaryIllegalOccupation b (15*b) = .inRange ∧
    range42 .enclosureOrReclamation b (15*b) = .inRange ∧
    range42 .ordinaryIllegalOccupation b (16*b) = .outOfRange ∧
    range42 .enclosureOrReclamation b (16*b) = .inRange := by
  simp [range42,band] <;> omega
theorem reference :
    route189 sample189 = .mayConsiderBenefit ∧
    route189 {sample189 with consent := some true} = .outside ∧
    route189 {sample189 with consent := none} = .missing := by decide
theorem streamGate (a b consent : Bool) :
    accept (fun n => if n = 0 then a else if n = 1 then b else consent) gate = true ↔
    route189 ⟨some a,some b,some consent,some true,some true,some true⟩ = .mayConsiderBenefit := by
  cases a <;> cases b <;> cases consent <;> decide
def intervalQ : Phrase Bool := .both (.atom false) (.atom true)
theorem seaGate (b f : Nat) :
    accept (fun i => if i then decide (f ≤ 20*b) else decide (10*b ≤ f)) intervalQ = true ↔
      range42 .enclosureOrReclamation b f = .inRange := by
  rw [exact_special]
  simp [accept,run,compile,intervalQ,band]
theorem unknownSignal (a : Bool) :
    (candidates [none] (fun _ => true)).any
      (fun x => decide (stopDuty ⟨.waiting,x.headD false⟩ = a)) = true := by
  cases a <;> decide
theorem terminalSingle (a : Bool) :
    (candidates [some true] (fun _ => true)).any
      (fun x => decide (stopDuty ⟨.waiting,x.headD false⟩ = a)) = true ↔ a = false := by
  cases a <;> decide
end Checks16

#print axioms Checks16.traffic
#print axioms Checks16.settlement
#print axioms Checks16.exclusion
#print axioms Checks16.invitationChangesOnlyTrigger
#print axioms Checks16.moneyLink
#print axioms Checks16.activity
#print axioms Checks16.reference
#print axioms Checks16.streamGate
#print axioms Checks16.seaGate
#print axioms Checks16.unknownSignal
#print axioms Checks16.terminalSingle
