import Compile
open Source42
namespace Check42
theorem direction (s m : F Nat) :
    (¬ ∃ t, eval t s = true ∧ eval t m = false) ↔
      ∀ t, eval t s = true → eval t m = true := by
  constructor
  · intro h t e
    cases b : eval t m with
    | true => rfl
    | false => exact (h ⟨t,e,b⟩).elim
  · rintro h ⟨t,p,q⟩
    exact Bool.false_ne_true (q.symm.trans (h t p))
end Check42

#print axioms Check42.direction
