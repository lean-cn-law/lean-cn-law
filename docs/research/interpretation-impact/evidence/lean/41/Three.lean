namespace R41A

variable {A : Type}

inductive Reach (B : A → Prop)
    (R : (A → Prop) → A → Prop) : A → Prop where
  | base {a} : B a → Reach B R a
  | step {P : A → Prop} {a} : R P a →
      (∀ x, P x → Reach B R x) → Reach B R a

theorem coverage_iff
    (B L : A → Prop) (R : (A → Prop) → A → Prop) :
    (∀ a, Reach B R a → L a) ↔
    ∃ I : A → Prop,
      (∀ a, B a → I a) ∧
      (∀ P a, R P a → (∀ x, P x → I x) → I a) ∧
      (∀ a, I a → L a) := by
  constructor
  · intro h
    exact ⟨Reach B R, fun _ hb => .base hb,
      fun _ _ hr hp => .step hr hp, h⟩
  · rintro ⟨I, hb, hs, hl⟩ a ha
    apply hl
    induction ha with
    | base h => exact hb _ h
    | step hr _ ih => exact hs _ _ hr ih

end R41A

namespace R41B
def FailureCompact {X P : Type} (R : P → X → Prop) : Prop :=
  (∀ p, ∃ x, ¬ R p x) →
  ∃ xs : List X, ∀ p, ∃ x, x ∈ xs ∧ ¬ R p x

theorem uniform_cover {X P : Type} (R : P → X → Prop)
    (hc : FailureCompact R)
    (hf : ∀ xs : List X, ∃ p, ∀ x ∈ xs, R p x) :
    ∃ p, ∀ x, R p x := by
  apply Classical.byContradiction
  intro hn
  have bad : ∀ p, ∃ x, ¬ R p x := by
    intro p
    apply Classical.byContradiction
    intro h
    apply hn
    refine ⟨p, ?_⟩
    intro x
    exact Classical.byContradiction (fun hx => h ⟨x, hx⟩)
  obtain ⟨xs, hxs⟩ := hc bad
  obtain ⟨p, hp⟩ := hf xs
  obtain ⟨x, hx, hbad⟩ := hxs p
  exact hbad (hp x hx)

theorem prefix_escape :
    (∀ n : Nat, ∃ c : Nat, ∀ w ≤ n, w ≤ c) ∧
    ¬ (∃ c : Nat, ∀ w, w ≤ c) := by
  constructor
  · exact fun n => ⟨n, fun _ hw => hw⟩
  · rintro ⟨c, hc⟩
    exact Nat.not_succ_le_self c (hc (c + 1))
end R41B

namespace R41C
theorem certify_iff {X I : Type}
    (T R : X → Prop) (Q : I → X → Prop) :
    (∀ S : X → Prop,
      (∀ i, (∃ x, S x ∧ Q i x) ↔ (∃ x, T x ∧ Q i x)) →
      ∀ x, S x → R x) ↔
    (∀ x, ¬ R x → ∃ i, Q i x ∧ ¬ (∃ y, T y ∧ Q i y)) := by
  classical
  constructor
  · intro h x hx
    apply Classical.byContradiction
    intro hn
    have he : ∀ i, (∃ y, (T y ∨ y = x) ∧ Q i y) ↔
        (∃ y, T y ∧ Q i y) := by
      intro i
      constructor
      · rintro ⟨y, hy, hq⟩
        cases hy with
        | inl ht => exact ⟨y, ht, hq⟩
        | inr e =>
          subst y
          exact Classical.byContradiction fun hz =>
            hn ⟨i, hq, hz⟩
      · rintro ⟨y, ht, hq⟩
        exact ⟨y, Or.inl ht, hq⟩
    exact hx (h (fun y => T y ∨ y = x) he x (Or.inr rfl))
  · intro h S he x hs
    apply Classical.byContradiction
    intro hx
    obtain ⟨i, hq, hz⟩ := h x hx
    exact hz ((he i).mp ⟨x, hs, hq⟩)
end R41C

#print axioms R41A.coverage_iff
#print axioms R41B.uniform_cover
#print axioms R41B.prefix_escape
#print axioms R41C.certify_iff
