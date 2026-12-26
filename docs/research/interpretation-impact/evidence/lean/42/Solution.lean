import Backward
open Source42
namespace Check42
theorem direction (s m : F Nat) :
    (¬ ∃ t, eval t s = true ∧ eval t m = false) ↔
      ∀ t, eval t s = true → eval t m = true := by
  rw [← Back42.witness s m, ← Back42.noGap s m]
  cases Back42.gap s m <;> decide
end Check42

#print axioms Check42.direction
