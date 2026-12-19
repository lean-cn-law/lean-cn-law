import Residual60
theorem r60_all_tests (W O A K V : Type) (real : W → Prop) (xs : List W) (obs : W → O)
    (ans : W → A) (test : K → W → V) (cat : List K) :
    (∀ ks : List K, List.Sublist ks cat →
      (∀ x y : W, x ∈ xs → y ∈ xs → obs x = obs y →
        (∀ k ∈ ks, test k x = test k y) → ans x = ans y) →
      (∀ x y : W, real x → real y → obs x = obs y →
        (∀ k ∈ ks, test k x = test k y) → ans x = ans y)) ↔
    (∀ x y : W, real x → real y → obs x = obs y → ans x ≠ ans y →
      ∃ a b : W, a ∈ xs ∧ b ∈ xs ∧ obs a = obs b ∧ ans a ≠ ans b ∧
        ∀ k ∈ cat, test k a ≠ test k b → test k x ≠ test k y) := by
  constructor
  · intro h x y rx ry o d
    have t := (Residual60.transfer real xs obs ans test cat).mp
      (fun q m s => h q m ((Residual60.onList _ _ _ _ _).mp s))
    obtain ⟨a,b,⟨ma,mb,e,u⟩,i⟩ := t x y rx ry o d
    exact ⟨a,b,ma,mb,e,u,i⟩
  · intro h ks m s
    apply (Residual60.transfer real xs obs ans test cat).mpr _ ks m
      ((Residual60.onList _ _ _ _ _).mpr s)
    intro x y rx ry o d
    obtain ⟨a,b,ma,mb,e,u,i⟩ := h x y rx ry o d
    exact ⟨a,b,⟨ma,mb,e,u⟩,i⟩
#print axioms r60_all_tests
