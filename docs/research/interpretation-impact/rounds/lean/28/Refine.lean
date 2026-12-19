namespace Refine29
variable {A : Type}
def learn (ok : A → Bool) (reject : A → A → Bool) : Nat → List A → List A
  | 0, _ => []
  | _+1, [] => []
  | n+1, x::xs => if ok x then x :: learn ok reject n xs
    else learn ok reject n (xs.filter fun y => !(reject x y))

theorem exact (ok : A → Bool) (reject : A → A → Bool)
    (safe : ∀ x y, ok x = false → ok y = true → reject x y = false)
    (n : Nat) (xs : List A) (budget : xs.length ≤ n) : learn ok reject n xs = xs.filter ok := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons => simp at budget
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      have k := Nat.le_of_succ_le_succ budget
      cases h : ok x with
      | true => simp [learn,h,ih xs k]
      | false =>
        have bound : (xs.filter fun y => !(reject x y)).length ≤ n :=
          Nat.le_trans (List.length_filter_le _ _) k
        simp only [learn,h,Bool.false_eq_true,↓reduceIte,ih _ bound,List.filter_cons,List.filter_filter]
        apply List.filter_congr
        intro y _
        cases t : ok y with
        | false => simp
        | true => simp [safe x y h t]

def sound (p : A → Bool) (reject : A → A → Bool) (x : A) :=
  reject x x = true ∧ ∀ y, p y = true → reject x y = false

theorem progress (p : A → Bool) (reject : A → A → Bool) (u : A → Prop)
    (cover : ∀ a, p a = true → u a) (x : A) (hx : u x) (q : sound p reject x) :
    (∀ y, p y = true → u y ∧ reject x y = false) ∧
    (∃ z, u z ∧ ¬(u z ∧ reject x z = false)) := by
  refine ⟨fun y h => ⟨cover y h,q.2 y h⟩,x,hx,?_⟩
  intro h
  exact Bool.noConfusion (h.2.symm.trans q.1)

theorem wrongUpperBound (p : A → Bool) (u : A → Prop)
    (x : A) (h : p x = true) (m : ¬u x)
    (r : A → Prop) (shrink : ∀ y, r y → u y) :
    ¬(∀ y, p y = true → r y) := fun c => m (shrink x (c x h))
end Refine29

#print axioms Refine29.exact
#print axioms Refine29.progress
#print axioms Refine29.wrongUpperBound
