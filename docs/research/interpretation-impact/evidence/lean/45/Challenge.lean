import Backward
open Source42 Back42
namespace Check45
theorem direction (s m r : F Nat) :
    gap s r = false ↔ gap (both s m) r = false ∧ gap (except s m) r = false := by
  simp only [noGap,except,conjunction,eval,Bool.and_eq_true]
  constructor
  · intro h
    exact ⟨fun t e => h t e.1,fun t e => h t e.1⟩
  · rintro ⟨a,b⟩ t e
    cases f : eval t m with
    | true => exact a t ⟨e,f⟩
    | false => exact b t ⟨e,by simp [f]⟩
end Check45
#print axioms Check45.direction
