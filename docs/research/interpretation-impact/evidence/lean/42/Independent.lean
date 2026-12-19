namespace R42A
theorem source_preservation
    {E V G J A : Type}
    (val : E → V) (allowed : G → Prop)
    (ok : G → J → V → Prop)
    (sat : V → A → Prop) (R : A → Prop)
    (joint : ∀ e, ∃ g, allowed g ∧
      ∀ j, ok g j (val e))
    (checked : ∀ g, allowed g → ∀ v,
      (∀ j, ok g j v) → ∀ a, sat v a → R a) :
    ∀ a, (∃ e, sat (val e) a) → R a := by
  intro a ha
  obtain ⟨e, he⟩ := ha
  obtain ⟨g, hg, hj⟩ := joint e
  exact checked g hg (val e) hj a he

theorem neg_upper {V : Type} (L S : V → Prop)
    (lower : ∀ v, L v → S v) :
    ∀ v, ¬ S v → ¬ L v := by
  intro v hn hl
  exact hn (lower v hl)
end R42A

namespace R42B
def upper {X Y M : Type} (f : X → Y) (A : M → X → Prop)
    (x : X) : Prop :=
  ∃ m t, A m t ∧ f t = f x

theorem upper_least {X Y M : Type} (f : X → Y)
    (A : M → X → Prop) (B : Y → Prop) :
    (∀ x, upper f A x → B (f x)) ↔
    (∀ m x, A m x → B (f x)) := by
  constructor
  · intro h m x hx
    exact h x ⟨m, x, hx, rfl⟩
  · intro h x hx
    obtain ⟨m, t, ht, he⟩ := hx
    exact he ▸ h m t ht

theorem upper_sound {X Y M : Type} (f : X → Y)
    (A : M → X → Prop) (T R : X → Prop)
    (source : ∃ m, ∀ x, T x → A m x)
    (cover : ∀ x, upper f A x → R x) :
    ∀ x, T x → R x := by
  obtain ⟨m, hm⟩ := source
  intro x hx
  exact cover x ⟨m, x, hm x hx, rfl⟩
end R42B

namespace R42C
theorem shared_frontend_obstruction
    {W Q : Type} (q : W → Q) (P : W → Prop)
    (x y : W) (h : q x = q y)
    (hx : P x) (hy : ¬ P y) :
    ¬ ∃ d : Q → Prop, ∀ w, P w ↔ d (q w) := by
  rintro ⟨d, hd⟩
  have t : d (q x) := (hd x).mp hx
  rw [h] at t
  exact hy ((hd y).mpr t)

theorem external_gap_cover
    {U : Type} (T C R : U → Prop)
    (cover : ∀ u, T u → ¬ R u → C u)
    (check : ∀ u, C u → R u) :
    ∀ u, T u → R u := by
  intro u ht
  apply Classical.byContradiction
  intro hn
  exact hn (check u (cover u ht hn))
end R42C

namespace R42D
theorem evidence_cover {M I : Type}
    (base good : M → Prop) (E : I → M → Prop)
    (J : I → Prop) :
    let live := fun t => base t ∧ ∀ i, J i → E i t
    ((∃ t, live t) ∧ ∀ t, live t → good t) ↔
    ((∃ t, live t) ∧ ∀ t, base t → ¬ good t →
      ∃ i, J i ∧ ¬ E i t) := by
  classical
  dsimp only
  constructor
  · rintro ⟨hw, h⟩
    refine ⟨hw, ?_⟩
    intro t hb hg
    apply Classical.byContradiction
    intro hn
    exact hg (h t ⟨hb, fun i hi =>
      Classical.byContradiction fun he => hn ⟨i, hi, he⟩⟩)
  · rintro ⟨hw, h⟩
    refine ⟨hw, ?_⟩
    rintro t ⟨hb, he⟩
    apply Classical.byContradiction
    intro hg
    obtain ⟨i, hi, hn⟩ := h t hb hg
    exact hn (he i hi)
end R42D

#print axioms R42A.source_preservation
#print axioms R42A.neg_upper
#print axioms R42B.upper_least
#print axioms R42B.upper_sound
#print axioms R42C.shared_frontend_obstruction
#print axioms R42C.external_gap_cover
#print axioms R42D.evidence_cover
