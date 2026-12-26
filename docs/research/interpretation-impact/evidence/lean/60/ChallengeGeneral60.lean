import Std

theorem r60_all_tests
    (W O A K V : Type) (real : W → Prop) (xs : List W)
    (obs : W → O) (ans : W → A) (test : K → W → V) (cat : List K) :
    (∀ ks : List K, List.Sublist ks cat →
      (∀ x y : W, x ∈ xs → y ∈ xs → obs x = obs y →
        (∀ k ∈ ks, test k x = test k y) → ans x = ans y) →
      ∀ x y : W, real x → real y → obs x = obs y →
        (∀ k ∈ ks, test k x = test k y) → ans x = ans y) ↔
    (∀ x y : W, real x → real y → obs x = obs y → ans x ≠ ans y →
      ∃ a b : W, a ∈ xs ∧ b ∈ xs ∧ obs a = obs b ∧ ans a ≠ ans b ∧
        (∀ k ∈ cat, test k a ≠ test k b → test k x ≠ test k y)) := by
  classical
  constructor
  · intro transfer x y hx hy hobs hdiff
    let ks := cat.filter (fun k => decide (test k x = test k y))
    have sub : List.Sublist ks cat := by
      unfold ks
      apply List.filter_sublist
    have member : ∀ k : K, k ∈ ks ↔ k ∈ cat ∧ test k x = test k y := by
      intro k
      simp [ks, List.mem_filter]
    apply Classical.byContradiction
    intro noWitness
    apply hdiff
    refine transfer ks sub ?_ x y hx hy hobs ?_
    · intro a b ha hb hab agree
      apply Classical.byContradiction
      intro different
      apply noWitness
      refine ⟨a, b, ha, hb, hab, different, ?_⟩
      intro k hk sep equal
      exact sep (agree k ((member k).mpr ⟨hk, equal⟩))
    · intro k hk
      exact ((member k).mp hk).2
  · intro witness ks sub sample x y hx hy hobs agree
    apply Classical.byContradiction
    intro different
    obtain ⟨a, b, ha, hb, hab, hdiff, covers⟩ := witness x y hx hy hobs different
    apply hdiff
    refine sample a b ha hb hab ?_
    intro k hk
    apply Classical.byContradiction
    intro sep
    exact covers k (sub.subset hk) sep (agree k hk)
