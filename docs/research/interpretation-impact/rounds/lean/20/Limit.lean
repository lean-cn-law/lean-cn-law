namespace Limit20
variable {X A : Type}
def image (P : X → Prop) (R : X → A → Prop) (a : A) :=
  ∃ x, P x ∧ R x a

theorem imageMono {W U : X → Prop} (R : X → A → Prop)
    (sub : ∀ x, W x → U x) (a : A) :
    image W R a → image U R a :=
  fun ⟨x,h,r⟩ => ⟨x,sub x h,r⟩

-- Exact possibly multi-valued stop for all intermediate completions.
theorem stopIff (W U : X → Prop) (R : X → A → Prop)
    (incl : ∀ x, W x → U x) :
    (∀ a, image U R a → image W R a) ↔
    ∀ P : X → Prop, (∀ x, W x → P x) → (∀ x, P x → U x) →
      ∀ a, image P R a ↔ image W R a := by
  constructor
  · intro h P l r a
    exact ⟨fun z => h a (imageMono R r a z),imageMono R l a⟩
  · exact fun h a => (h U incl (fun _ x => x) a).mp

def closedAt (L U : Nat → A → Prop) (n : Nat) := ∀ a, U n a → L n a

theorem stable {L U : Nat → A → Prop}
    (up : ∀ i j, i ≤ j → ∀ a, L i a → L j a)
    (down : ∀ i j, i ≤ j → ∀ a, U j a → U i a)
    {n m : Nat} (nm : n ≤ m) (h : closedAt L U n) : closedAt L U m :=
  fun a p => up n m nm a (h a (down n m nm a p))

-- Pointwise resolution and finite answer vocabulary suffice, even for infinite worlds.
theorem finiteAnswers (L U : Nat → A → Prop)
    (up : ∀ i j, i ≤ j → ∀ a, L i a → L j a)
    (down : ∀ i j, i ≤ j → ∀ a, U j a → U i a)
    (answers : List A) (all : ∀ a, a ∈ answers)
    (resolve : ∀ a, ∃ n, U n a → L n a) :
    ∃ n, ∀ m, n ≤ m → closedAt L U m := by
  have aux : ∀ items : List A, ∃ n, ∀ m, n ≤ m → ∀ a ∈ items, U m a → L m a := by
    intro items
    induction items with
    | nil => exact ⟨0,fun _ _ _ h => by cases h⟩
    | cons a xs ih =>
      obtain ⟨k,z⟩ := ih
      obtain ⟨n,h⟩ := resolve a
      refine ⟨max k n,?_⟩
      intro m e b w r
      rcases List.mem_cons.mp w with p | p
      · subst b
        have nm : n ≤ m := by omega
        exact up n m nm a (h (down n m nm a r))
      · exact z m (by omega) b p r
  obtain ⟨n,h⟩ := aux answers
  exact ⟨n,fun m e a => h m e a (all a)⟩

-- A decreasing integer potential bounds the number of strict refinements.
theorem budget (L U : Nat → A → Prop) (rank : Nat → Nat)
    (progress : ∀ n, ¬ closedAt L U n → rank (n+1) < rank n) :
    ∃ n, n ≤ rank 0 ∧ closedAt L U n := by
  apply Classical.byContradiction
  intro no
  have inv : ∀ n, n ≤ rank 0 + 1 → n + rank n ≤ rank 0 := by
    intro n
    induction n with
    | zero => intro; omega
    | succ k ih =>
      intro e
      have z := ih (by omega)
      have p := progress k (fun h => no ⟨k,by omega,h⟩)
      omega
  have q := inv (rank 0+1) (by omega)
  omega

-- If no answer can be excluded or witnessed at this level, shrinking worlds may not help.
def tail (n x : Nat) := x = 0 ∨ n < x
def pos (x : Nat) (a : Bool) := a = decide (0 < x)
theorem escape :
    (∀ x, (∀ n, tail n x) ↔ x = 0) ∧
    (∀ n, image (tail n) pos true) ∧
    ¬ image (fun x => x = 0) pos true ∧
    image (fun x => x = 0) pos false := by
  refine ⟨?_,fun n => ⟨n+1,.inr (by omega),by simp [pos]⟩,?_,⟨0,rfl,rfl⟩⟩
  · intro x
    exact ⟨fun h => (h x).resolve_right (Nat.lt_irrefl _),fun h _ => .inl h⟩
  · rintro ⟨x,rfl,p⟩
    cases p

theorem openButClosed :
    let R := fun (x a : Bool) => x = a
    (∀ a, image (fun _ => True) R a) ∧
    (∀ a, image (fun _ => True) R a → image (fun _ => True) R a) ∧
    (∃ x y, R x true ∧ R y false ∧ x ≠ y) :=
  ⟨fun a => ⟨a,trivial,rfl⟩,fun _ h => h,⟨true,false,rfl,rfl,by decide⟩⟩
end Limit20

#print axioms Limit20.imageMono
#print axioms Limit20.stopIff
#print axioms Limit20.stable
#print axioms Limit20.finiteAnswers
#print axioms Limit20.budget
#print axioms Limit20.escape
#print axioms Limit20.openButClosed
