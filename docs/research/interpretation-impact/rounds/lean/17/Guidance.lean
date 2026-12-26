namespace Applications17
open Ground17 Space17 CnLaw.Examples.GuidingCases
-- Slot 0 is the single positive route being checked. 1..6 name independent record fields.
def route : Nat → Option Unit := fun n => if n = 0 then some () else none
def fact (k : Nat) (v : Bool) : List (Rule Nat) := if v then [⟨k,[],k⟩] else []
def on (ruleBook : List (Rule Nat)) :=
  [0] ∈ generate route [()] [] ruleBook

def road (signal : Option Bool) : List (Rule Nat) :=
  [⟨90,[1],0⟩] ++ fact 1 (signal == some false)
theorem signal (s : Option Bool) :
    ([0] ∈ generate route [()] [] (road s)) ↔ assess90 s = some true := by
  cases s with
  | none => decide
  | some yes => cases yes <;> decide
theorem motion (e : Encounter) :
    ([0] ∈ generate route [()] [] (road (some e.signal))) ↔ stopDuty e = true := by
  rw [signal]
  cases e with
  | mk m s => cases m <;> cases s <;> decide
theorem distinctNegative :
    generate route [()] [] (road none) = generate route [()] [] (road (some true)) ∧
    assess90 none ≠ assess90 (some true) := by decide

def settlement (s : Settlement) : List (Rule Nat) :=
  [⟨166,[1,2,3,4,5],0⟩] ++ fact 1 s.scopedAgreement ++ fact 2 s.releaseObtained ++
    fact 3 s.nonperformance ++ fact 4 s.badFaithFound ++ fact 5 s.reductionRequested
theorem all166 (s : Settlement) : on (settlement s) ↔ fits166 s = true := by
  cases s with
  | mk a b c d e =>
    unfold on
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
def weak166 : List (Rule Nat) := [⟨166,[1,2,3,5],0⟩,⟨1,[],1⟩,⟨2,[],2⟩,⟨3,[],3⟩,⟨5,[],5⟩]
theorem faithOmitted :
    [0] ∈ generate route [()] [] weak166 ∧
    [0] ∉ generate route [()] [] (settlement {gc166 with badFaithFound := false}) ∧
    fits166 {gc166 with badFaithFound := false} = false := by decide

def bandBook (x y : Bool) : List (Rule Nat) :=
  [⟨178,[1,2],0⟩] ++ fact 1 x ++ fact 2 y
theorem bandIff (x y : Bool) : on (bandBook x y) ↔ x = true ∧ y = true := by
  unfold on
  cases x <;> cases y <;> decide
theorem low (b f : Nat) :
    on (bandBook (decide (5*b ≤ f)) (decide (f ≤ 15*b))) ↔
      range42 .ordinaryIllegalOccupation b f = .inRange := by
  rw [bandIff,exact_ordinary]
  simp
theorem high (b f : Nat) :
    on (bandBook (decide (10*b ≤ f)) (decide (f ≤ 20*b))) ↔
      range42 .enclosureOrReclamation b f = .inRange := by
  rw [bandIff,exact_special]
  simp [band]
theorem realAndTest :
    range42 .ordinaryIllegalOccupation base178 fine178 = .inRange ∧
    range42 .enclosureOrReclamation base178 fine178 = .inRange ∧
    range42 .ordinaryIllegalOccupation base178 (16*base178) = .outOfRange ∧
    range42 .enclosureOrReclamation base178 (16*base178) = .inRange := by decide

def stream (r : Stream189) : List (Rule Nat) :=
  [⟨189,[1,2,3,4,5,6],0⟩] ++ fact 1 (r.activeExclusive == some true) ++
  fact 2 (r.similarElsewhere == some true) ++ fact 3 (r.consent == some false) ++
  fact 4 (r.reductionRequested == some true) ++ fact 5 (r.lossHardToDetermine == some true) ++
  fact 6 (r.benefitEstablished == some true)
def unknown189 := {sample189 with consent := none}
def consent189 := {sample189 with consent := some true}
def gap189 := {sample189 with benefitEstablished := none}
theorem calibration189 :
    [0] ∈ generate route [()] [] (stream sample189) ∧
    [0] ∉ generate route [()] [] (stream consent189) ∧
    [0] ∉ generate route [()] [] (stream unknown189) ∧
    [0] ∉ generate route [()] [] (stream gap189) ∧
    route189 sample189 = .mayConsiderBenefit ∧ route189 consent189 = .outside ∧
    route189 unknown189 = .missing ∧ route189 gap189 = .benefitEvidenceNeeded := by decide
end Applications17

#print axioms Applications17.signal
#print axioms Applications17.motion
#print axioms Applications17.distinctNegative
#print axioms Applications17.all166
#print axioms Applications17.faithOmitted
#print axioms Applications17.bandIff
#print axioms Applications17.low
#print axioms Applications17.high
#print axioms Applications17.realAndTest
#print axioms Applications17.calibration189
