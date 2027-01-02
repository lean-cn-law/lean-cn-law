namespace Demand22
variable {A J : Type}
def hits (need : J → A → Prop) (s : A → Prop) := ∀ j, ∃ a, need j a ∧ s a
def viable (u : A → Prop) (need : J → A → Prop) (s : A → Prop) :=
  (∀ a, s a → u a) ∧ hits need s
def miss (s l r : A → Prop) := ∃ a, s a ∧ ¬ l a ∧ ¬ r a
def seen (l r : A → Prop) (a : A) := l a ∨ r a

theorem feasible (u : A → Prop) (need : J → A → Prop) :
    (∃ s, viable u need s) ↔ hits need u := by
  constructor
  · rintro ⟨s,h,g⟩ j
    obtain ⟨x,e,k⟩ := g j
    exact ⟨x,e,h x k⟩
  · exact fun h => ⟨u,fun _ e => e,h⟩

theorem avoid (u l r : A → Prop) (need : J → A → Prop) :
    (∃ s, viable u need s ∧ ¬ miss s l r) ↔ hits need (fun a => u a ∧ seen l r a) := by
  constructor
  · rintro ⟨s,⟨sub,h⟩,no⟩ j
    obtain ⟨a,g,p⟩ := h j
    refine ⟨a,g,sub a p,?_⟩
    by_cases q : l a
    · exact Or.inl q
    · exact Or.inr (Classical.byContradiction fun z => no ⟨a,p,q,z⟩)
  · intro h
    refine ⟨_,⟨fun _ e => e.1,h⟩,?_⟩
    rintro ⟨a,⟨_,p⟩,nl,nr⟩
    exact p.elim nl nr

theorem forced (u l r : A → Prop) (need : J → A → Prop) :
    (∀ s, viable u need s → miss s l r) ↔
      ∃ j, ∀ a, u a → need j a → ¬ seen l r a := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    have e : hits need (fun a => u a ∧ seen l r a) := by
      intro j
      apply Classical.byContradiction
      intro bad
      exact n ⟨j,fun a p q z => bad ⟨a,q,p,z⟩⟩
    obtain ⟨s,v,w⟩ := (avoid u l r need).mpr e
    exact w (h s v)
  · rintro ⟨j,z⟩ s ⟨h,b⟩
    obtain ⟨a,p,f⟩ := b j
    exact ⟨a,f,fun x => z a (h a f) p (.inl x),fun x => z a (h a f) p (.inr x)⟩

theorem safe (u l r : A → Prop) (need : J → A → Prop) (ok : hits need u) :
    (∀ s, viable u need s → ¬ miss s l r) ↔ ∀ a, u a → seen l r a := by
  constructor
  · intro h a p
    by_cases q : l a
    · exact .inl q
    · exact .inr (Classical.byContradiction fun z =>
        h u ⟨fun _ x => x,ok⟩ ⟨a,p,q,z⟩)
  · rintro h s v ⟨a,p,q,z⟩
    exact (h a (v.1 a p)).elim q z

-- Extra incompatibility constraints. Only reachability, not all of U, matters.
theorem reachable (possible : (A → Prop) → Prop) (l r : A → Prop) :
    (∀ s, possible s → ¬ miss s l r) ↔
    ∀ a, (∃ s, possible s ∧ s a) → seen l r a := by
  constructor
  · rintro h a ⟨s,v,p⟩
    by_cases q : l a
    · exact .inl q
    · exact .inr (Classical.byContradiction fun z => h s v ⟨a,p,q,z⟩)
  · rintro h s v ⟨a,p,q,z⟩
    exact (h a ⟨s,v,p⟩).elim q z

-- A common gap can be necessary without a fixed missing item.
theorem noFixed :
    let need : Unit → Bool → Prop := fun _ _ => True
    let u : Bool → Prop := fun _ => True
    let z : Bool → Prop := fun _ => False
    (∃ s, viable u need s) ∧ (∀ s, viable u need s → miss s z z) ∧
    ¬ (∃ a, ∀ s, viable u need s → s a) := by
  intro need u z
  refine ⟨⟨u,fun _ p => p, fun _ => ⟨false,trivial,trivial⟩⟩,
    (forced u z z need).mpr ⟨(), fun _ _ _ a => a.elim id id⟩,?_⟩
  rintro ⟨a,h⟩
  exact h (fun x => x ≠ a) ⟨fun _ _ => trivial,fun _ =>
    ⟨!a,trivial,by cases a <;> decide⟩⟩ rfl

-- If two exclusive supports cannot be used jointly, separate hits may be misleading.
theorem incompatible :
    let need : Bool → Option Bool → Prop := fun j a => a = none ∨ a = some j
    let c : Option Bool → Prop := fun a => a ≠ none
    let ok := fun s : Option Bool → Prop => ¬(s (some false) ∧ s (some true))
    hits need c ∧ (∃ s, hits need s ∧ ok s) ∧
    (∀ s, hits need s → ok s → s none) := by
  intro need c ok
  refine ⟨fun j => ⟨some j,.inr rfl,by simp [c]⟩,⟨fun a => a = none,
    fun _ => ⟨none,.inl rfl,rfl⟩,by simp [ok]⟩,?_⟩
  intro s h v
  obtain ⟨a,ha,pa⟩ := h false
  obtain ⟨b,hb,pb⟩ := h true
  rcases ha with rfl | rfl
  · exact pa
  rcases hb with rfl | rfl
  · exact pb
  exact (v ⟨pa,pb⟩).elim
end Demand22

#print axioms Demand22.feasible
#print axioms Demand22.avoid
#print axioms Demand22.forced
#print axioms Demand22.safe
#print axioms Demand22.reachable
#print axioms Demand22.noFixed
#print axioms Demand22.incompatible
