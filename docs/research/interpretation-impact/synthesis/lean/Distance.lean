import Future

namespace S1Distance
open S1Future
variable {A : Type} [DecidableEq A]

-- a is the one disputed cell. The two states initially agree elsewhere.
def force (a : A) (v : Bool) (x : A → Bool) (b : A) := if b = a then v else x b

-- There is a common change to other cells, limited to allowed, after which
-- the two answers differ. Assignment to a itself has no significance.
def separates (ps : List (List A)) (s : A → Bool) (a : A) (allowed : List A) : Prop :=
  ∃ t : A → Bool, (∀ b, b ≠ a → b ∉ allowed → t b = s b) ∧
    accepted ps (force a true t) ∧ ¬ accepted ps (force a false t)

-- To expose a, choose one winning plan and pay for its absent cells.
-- Every alternative not requiring a must retain an absent cell outside
-- that winning plan. A shared blocker can hit several alternatives.
def certificate (ps : List (List A)) (s : A → Bool) (a : A) (allowed : List A) : Prop :=
  ∃ p ∈ ps, a ∈ p ∧ (∀ b ∈ p, b ≠ a → s b = true ∨ b ∈ allowed) ∧
    ∀ q ∈ ps, a ∉ q → ∃ b ∈ q, b ∉ p ∧ (s b = false ∨ b ∈ allowed)

theorem orientation (ps : List (List A)) (t : A → Bool) (a : A) :
    accepted ps (force a false t) → accepted ps (force a true t) := by
  rintro ⟨p,hp,h⟩
  refine ⟨p,hp,?_⟩
  intro b hb
  by_cases eq : b = a
  · simp [force,eq]
  · simpa [force,eq] using h b hb

theorem separate_iff (ps : List (List A)) (s : A → Bool) (a : A) (allowed : List A) :
    separates ps s a allowed ↔ certificate ps s a allowed := by
  classical
  constructor
  · rintro ⟨t,off,⟨p,hp,win⟩,no⟩
    have pos : ∀ b ∈ p, b ≠ a → t b = true := by
      intro b hb ne
      simpa [force,ne] using win b hb
    have useA : a ∈ p := by
      apply Classical.byContradiction
      intro miss
      apply no
      refine ⟨p,hp,?_⟩
      intro b hb
      have ne : b ≠ a := fun e => miss (e ▸ hb)
      simpa [force,ne] using pos b hb ne
    refine ⟨p,hp,useA,?_,?_⟩
    · intro b hb ne
      by_cases paid : b ∈ allowed
      · exact .inr paid
      · exact .inl ((off b ne paid).symm.trans (pos b hb ne))
    · intro q hq avoid
      apply Classical.byContradiction
      intro bad
      apply no
      refine ⟨q,hq,?_⟩
      intro b hb
      have ne : b ≠ a := fun e => avoid (e ▸ hb)
      simp [force,ne]
      by_cases inside : b ∈ p
      · exact pos b inside ne
      · cases ht : t b with
        | true => rfl
        | false =>
          apply False.elim
          apply bad
          refine ⟨b,hb,inside,?_⟩
          by_cases paid : b ∈ allowed
          · exact .inr paid
          · exact .inl ((off b ne paid).symm.trans ht)
  · rintro ⟨p,hp,_,fill,block⟩
    let t : A → Bool := fun b => if b ∈ allowed then decide (b ∈ p) else s b
    refine ⟨t,fun b _ outside => by simp [t,outside],⟨p,hp,?_⟩,?_⟩
    · intro b hb
      by_cases ne : b = a
      · simp [force,ne]
      · rcases fill b hb ne with yes|yes
        · simp [force,t,hb,yes]
        · simp [force,t,hb,yes]
    · rintro ⟨q,hq,yes⟩
      have avoid : a ∉ q := by
        intro ha
        have h := yes a ha
        simp [force] at h
      obtain ⟨b,hb,out,off⟩ := block q hq avoid
      have ne : b ≠ a := fun e => avoid (e ▸ hb)
      have wrong := yes b hb
      rcases off with h|h <;> simp [force,t,ne,out,h] at wrong

-- The certificate is complete for every fixed budget, including budget zero.
theorem budget (ps : List (List A)) (s : A → Bool) (a : A) (k : Nat) :
    (∃ xs, List.length xs ≤ k ∧ separates ps s a xs) ↔
      ∃ xs, List.length xs ≤ k ∧ certificate ps s a xs := by
  simp only [separate_iff]
end S1Distance
