namespace Focus19
open Source19
variable {F : Type}

-- Frames ordered from the selected occurrence outwards to the root.
inductive Frame (F : Type) where
  | must (other : Rule F)
  | alternative (other : Rule F)
  | guardedBy (bar : Rule F)
  | excludes (body : Rule F)

def plug (a : Rule F) : Frame F → Rule F
  | .must b => .both a b
  | .alternative b => .any a b
  | .guardedBy b => .exceptIf a b
  | .excludes b => .exceptIf b a

def need : Frame F → Rule F × Bool
  | .must b | .excludes b => (b,true)
  | .alternative b | .guardedBy b => (b,false)

def run (g : F → Bool) : Frame F → Bool → Bool
  | .must b, x => x && eval g b
  | .alternative b, x => x || eval g b
  | .guardedBy b, x => x && !eval g b
  | .excludes b, x => eval g b && !x

def liftOut (g : F → Bool) (C : List (Frame F)) (x : Bool) :=
  C.foldl (fun u c => run g c u) x

theorem compile (g : F → Bool) (C : List (Frame F)) (a : Rule F) :
    eval g (C.foldl plug a) = liftOut g C (eval g a) := by
  induction C generalizing a with
  | nil => rfl
  | cons c t ih =>
    rw [List.foldl_cons,ih]
    cases c <;> rfl

theorem one (g : F → Bool) (c : Frame F) (x y : Bool) :
    run g c x ≠ run g c y ↔ x ≠ y ∧ eval g (need c).1 = (need c).2 := by
  cases c with
  | must b | alternative b | guardedBy b | excludes b =>
    simp only [run,need]
    cases eval g b <;> cases x <;> cases y <;> decide

theorem active (g : F → Bool) (C : List (Frame F)) (x y : Bool) :
    liftOut g C x ≠ liftOut g C y ↔
      x ≠ y ∧ ∀ c ∈ C, eval g (need c).1 = (need c).2 := by
  induction C generalizing x y with
  | nil => simp [liftOut]
  | cons c t ih =>
    change liftOut g t (run g c x) ≠ liftOut g t (run g c y) ↔ _
    rw [ih,one]
    simp [and_assoc]

theorem unmask (D : (F → Bool) → Prop) (a b : Rule F) (C : List (Frame F)) :
    (∃ g, D g ∧ eval g (C.foldl plug a) ≠ eval g (C.foldl plug b)) ↔
    ∃ g, D g ∧ eval g a ≠ eval g b ∧
      ∀ c ∈ C, eval g (need c).1 = (need c).2 := by
  simp only [compile,active]

-- The subrule test and every side condition must hold together.
theorem incompatible :
    let C : List (Frame Unit) := [.must (.atom ()), .alternative (.atom ())]
    (∀ c ∈ C, ∃ g, eval g (need c).1 = (need c).2) ∧
    ¬ ∃ g, liftOut g C true ≠ liftOut g C false := by
  dsimp only
  constructor
  · intro c h
    simp at h
    rcases h with rfl | rfl
    · exact ⟨fun _ => true,rfl⟩
    · exact ⟨fun _ => false,rfl⟩
  · rintro ⟨g,h⟩
    have q := (active _ _ _ _).mp h
    have a : g () = true := q.2 (.must (.atom ())) (by simp)
    have b : g () = false := q.2 (.alternative (.atom ())) (by simp)
    exact Bool.noConfusion (a.symm.trans b)
end Focus19

#print axioms Focus19.compile
#print axioms Focus19.one
#print axioms Focus19.active
#print axioms Focus19.unmask
#print axioms Focus19.incompatible
