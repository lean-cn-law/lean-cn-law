namespace Local28
variable {W I V : Type}
def synth (features : I → W → V) (P : W → Prop) (x : W) :=
  ∀ i, ∃ y, P y ∧ features i x = features i y

theorem included (f : I → W → V) (P : W → Prop) (x : W) (p : P x) :
    synth f P x := fun _ => ⟨x,p,rfl⟩

theorem criterion (f : I → W → V) (P : W → Prop) :
    (∀ x, synth f P x ↔ P x) ↔
    (∀ x, ¬ P x → ∃ i, ∀ y, P y → f i x ≠ f i y) := by
  constructor
  · intro h x n
    have z := Classical.not_forall.mp (show ¬ ∀ i, ∃ y, P y ∧ f i x = f i y
      from fun t => n ((h x).mp t))
    obtain ⟨i,p⟩ := z
    exact ⟨i,fun y q e => p ⟨y,q,e⟩⟩
  · intro h x
    refine ⟨fun a => Classical.byContradiction fun n => ?_,included f P x⟩
    obtain ⟨i,r⟩ := h x n
    obtain ⟨y,p,e⟩ := a i
    exact r y p e

theorem byClause {J : Type} (f : I → W → V) (P : W → Prop)
    (cl : J → W → Prop) (spec : ∀ x, P x ↔ ∀ j, cl j x)
    (locality : ∀ j, ∃ i, ∀ x y, f i x = f i y → cl j x → cl j y)
    (x : W) : synth f P x ↔ P x := by
  refine ⟨fun h => (spec x).mpr ?_,included _ _ _⟩
  intro j
  obtain ⟨i,hj⟩ := locality j
  obtain ⟨y,p,e⟩ := h i
  exact hj y x e.symm ((spec y).mp p j)

theorem localBounds (f : I → W → V) (P : W → Prop)
    (low high : I → V → Prop)
    (l : ∀ i v, low i v → ∃ y, P y ∧ f i y = v)
    (u : ∀ i y, P y → high i (f i y))
    (lossless : ∀ x, synth f P x → P x) (x : W) :
    ((∀ i, low i (f i x)) → P x) ∧ (P x → ∀ i, high i (f i x)) := by
  constructor
  · intro a
    apply lossless
    intro i
    obtain ⟨y,p,e⟩ := l i _ (a i)
    exact ⟨y,p,e.symm⟩
  · exact fun p i => u i x p

-- Rows are input bits indexed by some k and one output bit indexed by none.
def graph (x : Option I → Bool) : Prop := x none = true ↔ ∀ i, x (some i) = true
def bad (i : Option I) := i.isSome

theorem excluded : ¬ graph (bad (I:=I)) := by
  intro h
  exact Bool.noConfusion (h.mpr (fun _ => rfl))

theorem everyProperView [DecidableEq I] (v : Option I → Prop)
    (proper : ∃ k, ¬v k) : ∃ y, graph y ∧ ∀ j, v j → y j = bad j := by
  obtain ⟨k,h⟩ := proper
  cases k with
  | none =>
    refine ⟨fun _ => true, ⟨fun _ _ => rfl,fun _ => rfl⟩,?_⟩
    intro j p
    cases j with
    | none => contradiction
    | some => rfl
  | some i =>
    let y := fun j : Option I => if j = some i then false else bad j
    refine ⟨y,⟨?_,?_⟩,?_⟩
    · intro a
      simp [y,bad] at a
    · intro a
      have q := a i
      simp [y] at q
    · intro j p
      have ne : j ≠ some i := fun e => h (e ▸ p)
      simp [y,ne]

theorem width [DecidableEq I] {J : Type} (scope : J → Option I → Prop)
    (proper : ∀ j, ∃ k, ¬ scope j k) :
    (∀ j, ∃ y, graph y ∧ ∀ k, scope j k → y k = bad k) ∧ ¬graph (bad (I:=I)) :=
  ⟨fun j => everyProperView _ (proper j),excluded⟩
end Local28

#print axioms Local28.included
#print axioms Local28.criterion
#print axioms Local28.byClause
#print axioms Local28.localBounds
#print axioms Local28.excluded
#print axioms Local28.everyProperView
#print axioms Local28.width
