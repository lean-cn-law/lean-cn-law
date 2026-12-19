namespace Post20
open CnLaw.Semantics.TortLiabilityBoundaries
def output (n : Nat) := selfRiskParticipantOutcome
  (n.testBit 4) (n.testBit 3) (n.testBit 2) (n.testBit 1) (n.testBit 0)
theorem control :
    [12,20,24,29,30,28].map output =
    [.otherLawApplies,.otherLawApplies,.otherLawApplies,
      .ordinaryLiability,.ordinaryLiability,.noLiability] := by decide
theorem never (n : Nat) (h : n ∈ [12,20,24,29,30]) : output n ≠ .noLiability := by
  simp at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> decide
end Post20

#print axioms Post20.control
#print axioms Post20.never
