namespace Ballot
open Meeting
def record (n p y : Nat) : RecallCase :=
  { charterWitness with
    attendance := {charterWitness.attendance with eligible := n, onsite := p}
    yes := y
    councilConvenes := .established }

def normalized (n p y : Nat) := 0 < n ∧ y ≤ p ∧ p ≤ n

theorem presence (n p y : Nat) (hp : p ≤ n) :
    presenceStatus (record n p y).attendance = .ofBool (decide (2*n ≤ 3*p)) := by
  simp [presenceStatus,basePresence,record,charterWitness,Nat.not_lt.mpr hp]
  by_cases a : 2*n ≤ 3*p <;> simp [a,FactStatus.ofBool]

theorem decision (n y : Nat) (hy : y ≤ n) :
    decisionPasses n y = .ofBool (decide (2*n ≤ 3*y)) := by
  simp [decisionPasses,hy,twoThirdsReached]

theorem status (n p y : Nat) :
    literalRecall (record n p y) =
      FactStatus.and (presenceStatus (record n p y).attendance) (decisionPasses n y) := by
  let a := presenceStatus (record n p y).attendance
  let b := decisionPasses n y
  change FactStatus.all [FactStatus.all [.established,a,.established,.established],
    .established,b] = FactStatus.and a b
  cases a <;> cases b <;> rfl

theorem exactDisagreement (n p y : Nat) (hp : p ≤ n) (hy : y ≤ n) :
    literalRecall (record n p y) ≠ decisionPasses n y ↔
      3*p < 2*n ∧ 2*n ≤ 3*y := by
  rw [status,presence n p y hp,decision n y hy]
  by_cases a : 2*n ≤ 3*p <;> by_cases b : 2*n ≤ 3*y <;>
    simp [a,b,FactStatus.ofBool,FactStatus.and] <;> omega

theorem sameDecision (n p y : Nat) (ok : normalized n p y) :
    literalRecall (record n p y) = decisionPasses n y := by
  obtain ⟨_,yp,pn⟩ := ok
  exact Classical.byContradiction fun ne => by
    have bad := (exactDisagreement n p y pn (by omega)).mp ne
    omega

theorem cannotSeparate (n p y : Nat) (ok : normalized n p y) :
    decisionPasses n y = .established →
      presenceStatus (record n p y).attendance = .established := by
  obtain ⟨_,yp,pn⟩ := ok
  rw [decision n y (by omega),presence n p y pn]
  by_cases yes : 2*n ≤ 3*y
  · have pres : 2*n ≤ 3*p := by omega
    simp [pres,FactStatus.ofBool]
  · simp [yes,FactStatus.ofBool]

-- Replacing the whole membership by turnout is a test mutation only.
def turnout (p y : Nat) := decisionPasses p y

theorem mutation (n p y : Nat) (h : normalized n p y) :
    literalRecall (record n p y) ≠ turnout p y ↔ 2*p ≤ 3*y ∧ 3*y < 2*n := by
  rw [sameDecision _ _ _ h]
  obtain ⟨_,yp,pn⟩ := h
  unfold turnout
  rw [decision n y (by omega),decision p y yp]
  by_cases a : 2*n ≤ 3*y <;> by_cases b : 2*p ≤ 3*y <;>
    simp [a,b,FactStatus.ofBool] <;> omega

theorem casesAtBoundary :
    literalRecall (record 60 39 40) = .negated ∧ decisionPasses 60 40 = .established ∧
    ¬normalized 60 39 40 ∧
    normalized 60 40 27 ∧ literalRecall (record 60 40 27) = .negated ∧
    presenceStatus (record 60 40 27).attendance = .established ∧ turnout 40 27 = .established ∧
    literalRecall (record 60 40 40) = .established := by unfold normalized; decide

def proxy (q : FactStatus) : RecallCase :=
  { record 60 39 40 with attendance :=
    {(record 60 39 40).attendance with proxied := 1, proxiesQualify := q} }

theorem proxyMatters :
    literalRecall (proxy .established) = .established ∧
    literalRecall (proxy .undetermined) = .undetermined ∧
    literalRecall (proxy .negated) = .negated ∧
    decisionPasses 60 40 = .established := by decide

theorem notSameQuestion :
    normalized 60 39 20 ∧ normalized 60 40 20 ∧
    literalRecall (record 60 39 20) = literalRecall (record 60 40 20) ∧
    councilSession (record 60 39 20) ≠ councilSession (record 60 40 20) := by unfold normalized; decide
def changedDenominator (n p y : Nat) :=
  FactStatus.and (presenceStatus (record n p y).attendance) (turnout p y)

theorem denominatorOnly (n p y : Nat) (ok : normalized n p y) :
    literalRecall (record n p y) ≠ changedDenominator n p y ↔
      2*n ≤ 3*p ∧ 2*p ≤ 3*y ∧ 3*y < 2*n := by
  rw [sameDecision _ _ _ ok]
  obtain ⟨_,yp,pn⟩ := ok
  unfold changedDenominator turnout
  rw [presence _ _ _ pn,decision n y (by omega),decision p y yp]
  by_cases a : 2*n ≤ 3*y <;> by_cases b : 2*p ≤ 3*y <;> by_cases c : 2*n ≤ 3*p <;>
    simp [a,b,c,FactStatus.ofBool,FactStatus.and] <;> omega
end Ballot

#print axioms Ballot.presence
#print axioms Ballot.decision
#print axioms Ballot.status
#print axioms Ballot.exactDisagreement
#print axioms Ballot.sameDecision
#print axioms Ballot.cannotSeparate
#print axioms Ballot.mutation
#print axioms Ballot.casesAtBoundary
#print axioms Ballot.proxyMatters
#print axioms Ballot.notSameQuestion
#print axioms Ballot.denominatorOnly
