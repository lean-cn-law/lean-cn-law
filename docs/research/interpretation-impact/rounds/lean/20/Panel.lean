namespace Panel20
variable {X I : Type}
def original (p : X → I → Prop) (x : X) := ∀ i, p x i
def omitSet (p : X → I → Prop) (drop : I → Prop) (x : X) :=
  ∀ i, ¬drop i → p x i

-- A complete panel for forced denial and every nonempty deletion, under a given domain.
def adequate (D T : X → Prop) (p : X → I → Prop) :=
  (∃ x, D x ∧ T x ∧ original p x) ∧
  ∀ drop : I → Prop, (∃ i, drop i) →
    ∃ x, D x ∧ T x ∧ ¬original p x ∧ omitSet p drop x

theorem characterization (D T : X → Prop) (p : X → I → Prop) :
    adequate D T p ↔
    (∃ x, D x ∧ T x ∧ original p x) ∧
    ∀ i, ∃ x, D x ∧ T x ∧ ¬p x i ∧ ∀ j, j ≠ i → p x j := by
  constructor
  · rintro ⟨pos,h⟩
    refine ⟨pos,?_⟩
    intro i
    obtain ⟨x,d,t,n,q⟩ := h (fun j => j = i) ⟨i,rfl⟩
    refine ⟨x,d,t,?_,q⟩
    intro a
    apply n
    intro j
    by_cases e : j = i
    · exact e.symm ▸ a
    · exact q j e
  · rintro ⟨pos,h⟩
    refine ⟨pos,?_⟩
    rintro drop ⟨i,e⟩
    obtain ⟨x,d,t,n,q⟩ := h i
    exact ⟨x,d,t,fun all => n (all i),fun j u => q j (fun eq => u (eq.symm ▸ e))⟩

-- A different row is necessary for each literal and one additional row for success.
theorem distinctRows (D T : X → Prop) (p : X → I → Prop) (h : adequate D T p) :
    ∃ w : Option I → X, Function.Injective w ∧ ∀ o, D (w o) ∧ T (w o) := by
  obtain ⟨⟨a,d,t,pos⟩,s⟩ := (characterization D T p).mp h
  let f := fun i => Classical.choose (s i)
  have spec (i : I) : D (f i) ∧ T (f i) ∧ ¬p (f i) i ∧ ∀ j, j ≠ i → p (f i) j :=
    Classical.choose_spec (s i)
  let w : Option I → X := fun o => o.elim a f
  refine ⟨w,?_,?_⟩
  · intro o u eq
    cases o with
    | none =>
      cases u with
      | none => rfl
      | some j =>
        change a = f j at eq
        exact ((spec j).2.2.1 (eq ▸ pos j)).elim
    | some i =>
      cases u with
      | none =>
        change f i = a at eq
        exact ((spec i).2.2.1 (eq.symm ▸ pos i)).elim
      | some j =>
        change f i = f j at eq
        by_cases e : i = j
        · rw [e]
        · exact ((spec i).2.2.1 (eq.symm ▸ (spec j).2.2.2 i e)).elim
  · intro o
    cases o with
    | none => exact ⟨d,t⟩
    | some i => exact ⟨(spec i).1,(spec i).2.1⟩

-- On Boolean literal vectors where true means satisfied, this lower bound is attained.
def star (o : Option I) (j : I) := o ≠ some j
theorem starExact (D : (I → Prop) → Prop) (legal : ∀ o, D (star o)) :
    adequate D (fun x => ∃ o, x = star o) (fun x => x) := by
  apply (characterization _ _ _).mpr
  refine ⟨⟨star none,legal none,⟨none,rfl⟩,fun i => by simp [star]⟩,?_⟩
  intro i
  exact ⟨star (some i),legal _,⟨some i,rfl⟩,fun n => n rfl,
    fun j e h => e (Option.some.inj h).symm⟩
end Panel20

#print axioms Panel20.characterization
#print axioms Panel20.distinctRows
#print axioms Panel20.starExact
