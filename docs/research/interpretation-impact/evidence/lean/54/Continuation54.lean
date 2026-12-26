import Std

namespace Continuation54
variable {E P S : Type}

structure Machine (E P S : Type) where
  start : S
  step : S → E → S
  out : S → P → Prop

def run (m : Machine E P S) (x : List E) := x.foldl m.step m.start

variable (L : List E → P → Prop)
def Correct (m : Machine E P S) := ∀ x, m.out (run m x) = L x
def Same (x y : List E) := ∀ w : List E, L (x ++ w) = L (y ++ w)

-- Keep the list identities elementary to isolate the quotient axiom.
theorem lower (m : Machine E P S) (ok : Correct L m) (x y : List E)
    (e : run m x = run m y) : Same L x y := by
  intro w
  have splitRun (z : List E) (s : S) :
      (z ++ w).foldl m.step s = w.foldl m.step (z.foldl m.step s) := by
    induction z generalizing s with
    | nil => rfl
    | cons a _ ih => exact ih (m.step s a)
  rw [← ok (x ++ w), ← ok (y ++ w)]
  unfold run at e ⊢
  rw [splitRun, splitRun, e]

theorem emptyTail (x : List E) : x ++ [] = x := by
  induction x with
  | nil => rfl
  | cons a _ ih => exact congrArg (List.cons a) ih

theorem joinTail (x z w : List E) : (x ++ z) ++ w = x ++ (z ++ w) := by
  induction x with
  | nil => rfl
  | cons a _ ih => exact congrArg (List.cons a) ih

theorem right (x y : List E) (h : Same L x y) (z : List E) :
    Same L (x ++ z) (y ++ z) := by
  intro w
  rw [joinTail, joinTail]
  exact h (z ++ w)

abbrev State := Quot (Same L)
def tag (x : List E) : State L := Quot.mk (Same L) x

def canonical : Machine E P (State L) where
  start := tag L []
  step q a := Quot.liftOn q (fun x => tag L (x ++ [a]))
    (fun x y h => Quot.sound (right L x y h [a]))
  out q := Quot.liftOn q L (by
    intro x y h
    have e := h []
    rw [emptyTail, emptyTail] at e
    exact e)

theorem reaches (x : List E) : run (canonical L) x = tag L x := by
  suffices ∀ z : List E, x.foldl (canonical L).step (tag L z) = tag L (z ++ x) from this []
  induction x with
  | nil => exact fun z => (congrArg (tag L) (emptyTail z)).symm
  | cons a xs ih =>
    intro z
    exact (ih (z ++ [a])).trans (congrArg (tag L) (joinTail z [a] xs))

theorem attained : Correct L (canonical L) :=
  fun x => congrArg (canonical L).out (reaches L x)

theorem exactClasses (x y : List E) :
    run (canonical L) x = run (canonical L) y ↔ Same L x y := by
  refine ⟨lower L _ (attained L) x y, ?_⟩
  intro h
  rw [reaches, reaches]
  exact Quot.sound h

-- Histories identified by the actual state give a choice-free reachable carrier.
abbrev Reach (m : Machine E P S) := Quot (fun x y => run m x = run m y)
def embed (m : Machine E P S) : Reach m → S :=
  Quot.lift (run m) (fun _ _ h => h)
def project (m : Machine E P S) (ok : Correct L m) : Reach m → State L :=
  Quot.lift (tag L) (fun x y e => Quot.sound (lower L m ok x y e))

theorem minimum (m : Machine E P S) (ok : Correct L m) :
    (∀ a b : Reach m, embed m a = embed m b → a = b) ∧
    (∀ q : State L, ∃ a : Reach m, project L m ok a = q) := by
  constructor
  · intro a b
    obtain ⟨x, rfl⟩ := Quot.exists_rep a
    obtain ⟨y, rfl⟩ := Quot.exists_rep b
    exact fun h => Quot.sound (r := fun u v => run m u = run m v) (a := x) (b := y) h
  · intro q
    obtain ⟨x, rfl⟩ := Quot.exists_rep q
    exact ⟨Quot.mk _ x, rfl⟩

-- A single reading becomes available on the second input and stays available.
def demo (x : List Unit) (_ : Unit) : Prop :=
  match x with
  | _ :: _ :: _ => True
  | _ => False

theorem three :
    demo [] = demo [()] ∧
    (∀ q : State demo, q = tag demo [] ∨ q = tag demo [()] ∨ q = tag demo [(), ()]) ∧
    (∀ (T : Type) (m : Machine Unit Unit T), Correct demo m →
      run m [] ≠ run m [()] ∧ run m [] ≠ run m [(), ()] ∧ run m [()] ≠ run m [(), ()]) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro q
    obtain ⟨x, rfl⟩ := Quot.exists_rep q
    cases x with
    | nil => exact Or.inl rfl
    | cons a xs =>
      cases xs with
      | nil =>
        cases a
        exact Or.inr (Or.inl rfl)
      | cons b ys =>
        exact Or.inr (Or.inr (Quot.sound
          (show Same demo (a :: b :: ys) [(), ()] from fun _ => rfl)))
  · intro T m ok
    have apart (u v w : List Unit) (no : ¬demo (u ++ w) ()) (yes : demo (v ++ w) ()) :
        run m u ≠ run m v := by
      intro h
      rw [← lower demo m ok u v h w] at yes
      exact no yes
    exact ⟨apart [] [()] [()] (fun p => p) True.intro,
      apart [] [(), ()] [] (fun p => p) True.intro,
      apart [()] [(), ()] [] (fun p => p) True.intro⟩

end Continuation54

#print axioms Continuation54.lower
#print axioms Continuation54.emptyTail
#print axioms Continuation54.joinTail
#print axioms Continuation54.right
#print axioms Continuation54.reaches
#print axioms Continuation54.attained
#print axioms Continuation54.exactClasses
#print axioms Continuation54.minimum
#print axioms Continuation54.three
