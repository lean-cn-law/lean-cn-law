import Backward
open Source42 Back42
namespace Check45
theorem direction (s m r : F Nat) :
    gap s r = false → gap (both s m) r = false := by
  simp only [noGap,conjunction,Bool.and_eq_true]
  exact fun h t a => h t a.1
end Check45
#print axioms Check45.direction
