import Backward
open Source42 Back42
namespace Check45
theorem direction (s m r : F Nat) :
    gap s r = false ↔ gap (both s m) r = false ∧ gap (except s m) r = false := by
  rw [noGap,noGap,noGap]
  constructor
  · intro h
    constructor <;> intro t a <;> apply h <;> simp only [except,conjunction,Bool.and_eq_true] at a <;> exact a.1
  · rintro ⟨first,second⟩ t a
    cases e : eval t m
    · exact second t (by simp [except,conjunction,eval,a,e])
    · exact first t (by simp [conjunction,a,e])
end Check45
#print axioms Check45.direction
