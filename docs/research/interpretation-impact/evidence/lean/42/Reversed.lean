import Backward
open Source42
namespace Check42
theorem direction (s m : F Nat) :
    (¬ ∃ t, eval t m = true ∧ eval t s = false) ↔
      ∀ t, eval t m = true → eval t s = true := by
  rw [← Back42.witness m s, ← Back42.noGap m s]
  cases Back42.gap m s <;> decide
end Check42

#print axioms Check42.direction
