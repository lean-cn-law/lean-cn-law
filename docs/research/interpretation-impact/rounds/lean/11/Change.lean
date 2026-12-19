namespace Change
variable {X I Y Z : Type}
-- Each row x is one fully joined fact record. Interpretation membership may change.
def answers (s : X → I → Prop) (f : X → I → Y) (x : X) (v : Y) :=
  ∃ i, s x i ∧ f x i = v

def covered (s t : X → I → Prop) (f g : X → I → Y) (x : X) :=
  ∀ i, s x i → ∃ j, t x j ∧ g x j = f x i

theorem transfer (s t : X → I → Prop) (f g : X → I → Y) (x : X) :
    covered s t f g x ↔ ∀ v, answers s f x v → answers t g x v := by
  constructor
  · rintro h v ⟨i,hi,rfl⟩
    exact h i hi
  · intro h i hi
    exact h _ ⟨i,hi,rfl⟩

theorem exact (s t : X → I → Prop) (f g : X → I → Y) (x : X) :
    (∀ v, answers s f x v ↔ answers t g x v) ↔
       covered s t f g x ∧ covered t s g f x := by
  rw [transfer,transfer]
  exact ⟨fun h => ⟨fun v => (h v).mp,fun v => (h v).mpr⟩,
         fun ⟨a,b⟩ v => ⟨a v,b v⟩⟩

theorem narrow (s t : X → I → Prop) (f g : X → I → Y) (x : X)
    (h : covered t s g f x) (q : Y → Prop)
    (prior : ∀ i, s x i → q (f x i)) : ∀ j, t x j → q (g x j) := by
  intro j hj
  obtain ⟨i,hi,e⟩ := h j hj
  rw [← e]
  exact prior i hi

theorem nonvacuous (s t : X → I → Prop) (f g : X → I → Y) (x : X)
    (h : covered t s g f x) (existsNow : ∃ j, t x j)
    (q : Y → Prop) (prior : ∀ i, s x i → q (f x i)) :
    ∃ v, answers t g x v ∧ q v := by
  obtain ⟨j,hj⟩ := existsNow
  exact ⟨_,⟨j,hj,rfl⟩,narrow s t f g x h q prior _ hj⟩

-- A particular opinion needs the same admissible interpretation, not a substitute.
def carry (s t : X → I → Prop) (f g : X → I → Y) (p : Y → Z) (x : X) :=
  ∀ i, s x i → t x i ∧ p (f x i) = p (g x i)

theorem identity (s t : X → I → Prop) (f g : X → I → Y) (p : Y → Z) (x : X) :
    carry s t f g p x ↔
      covered s t (fun w i => (i,p (f w i))) (fun w i => (i,p (g w i))) x := by
  constructor
  · intro h i hi
    exact ⟨i,(h i hi).1,Prod.ext rfl (h i hi).2.symm⟩
  · intro h i hi
    obtain ⟨j,hj,e⟩ := h i hi
    obtain ⟨rfl,k⟩ := Prod.mk.inj e
    exact ⟨hj,k.symm⟩

-- Delta checking. Only a new or altered interpretation needs a matching old output
-- in this direction. Symmetry is required to preserve the entire set.
theorem delta (s t : X → I → Prop) (f g : X → I → Y) (x : X) :
    covered t s g f x ↔
    ∀ j, t x j → (¬ (s x j ∧ f x j = g x j)) → answers s f x (g x j) := by
  constructor
  · exact fun h j hj _ => h j hj
  · intro h j hj
    by_cases keep : s x j ∧ f x j = g x j
    · exact ⟨j,keep⟩
    · exact h j hj keep

-- Actual changes compared with a sound over-approximation and a witnessed subset.
def clean (d : X → Prop) (old new : X → Y) := ∀ x, d x → old x = new x
theorem sandwich {lo d hi : X → Prop} (old new : X → Y)
    (l : ∀ x, lo x → d x) (h : ∀ x, d x → hi x) :
    (clean hi old new → clean d old new) ∧
    ((∃ x, lo x ∧ old x ≠ new x) → ¬ clean d old new) := by
  constructor
  · exact fun a x hx => a x (h x hx)
  · rintro ⟨x,hx,w⟩ ok
    exact w (ok x (l x hx))

-- Composition: equality of a displayed decision supports only consumers factoring
-- through that displayed observation. Characterize *all* safe downstream queries.
theorem factors (p : Y → Z) (q : Y → I) :
    (∀ a b, p a = p b → q a = q b) ↔
      ∃ k : {z : Z // ∃ y, p y = z} → I, ∀ y, k ⟨p y, y, rfl⟩ = q y := by
  constructor
  · intro h
    exact ⟨fun z => q (Classical.choose z.property),
      fun y => h _ _ (Classical.choose_spec (show ∃ a, p a = p y from ⟨y,rfl⟩))⟩
  · rintro ⟨k,h⟩ a b ab
    rw [← h a,← h b]
    exact congrArg k (Subtype.ext ab)

theorem splice {d e : X → Prop} {a b c : X → Y}
    (h : clean d a b) (k : clean e b c) :
    clean (fun x => d x ∧ e x) a c :=
  fun x w => (h x w.1).trans (k x w.2)
end Change

#print axioms Change.transfer
#print axioms Change.exact
#print axioms Change.narrow
#print axioms Change.nonvacuous
#print axioms Change.identity
#print axioms Change.delta
#print axioms Change.sandwich
#print axioms Change.factors
#print axioms Change.splice
