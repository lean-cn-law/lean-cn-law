theorem coverage {I Y : Type} (ok tested : I → Prop) (val : I → Y)
    :
    (∀ i, ok i → ∃ j, tested j ∧ val i = val j) ↔
    (∀ P : Y → Prop, (∀ j, tested j → P (val j)) → ∀ i, ok i → P (val i)) := by
  constructor
  · intro h P hp i hi
    obtain ⟨j,hj,e⟩ := h i hi
    rw [e]
    exact hp j hj
  · intro h
    exact h (fun y => ∃ j, tested j ∧ y = val j) (fun j hj => ⟨j,hj,rfl⟩)
#print axioms coverage

theorem missingCorner :
    (∀ x y : Bool, ¬ (x = true ∧ y = true) → (x && y) = false) ∧
    (∀ x : Bool, ∃ y : Bool, ¬ (x = true ∧ y = true)) ∧
    (∀ y : Bool, ∃ x : Bool, ¬ (x = true ∧ y = true)) ∧
    (true && true) = true := by decide
theorem intervalExact {I : Type} (out : I → Nat) (lo hi : I)
    (bounds : ∀ i, out lo ≤ out i ∧ out i ≤ out hi) :
    (∀ i, out i = out lo) ↔ out lo = out hi := by
  constructor
  · intro h
    exact (h hi).symm
  · intro eq i
    have le := (bounds i).2
    rw [← eq] at le
    exact Nat.le_antisymm le (bounds i).1
theorem falseAgreement :
    (∀ x : Bool, (if x then none else (some false : Option Bool)) ≠ some true) ∧
    ¬ (∀ x : Bool, (if x then none else (some false : Option Bool)) = some false) := by
  decide
#print axioms missingCorner
#print axioms intervalExact
#print axioms falseAgreement
