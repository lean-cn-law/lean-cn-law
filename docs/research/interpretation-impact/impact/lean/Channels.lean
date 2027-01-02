import Std
/- A single comparison point is a jointly feasible world containing
   BOTH versioned records. V can be a whole relation, not just a bit. -/
namespace Channel
variable {W Q V A : Type}

def Covers (D : W → Prop) (q r : W → Q) (a b : W → V) :=
  ∀ w, D w → a w ≠ b w → q w ≠ r w

theorem cover_iff (D : W → Prop) (q r : W → Q) (a b : W → V) :
    Covers D q r a b ↔ ∀ w, D w → q w = r w → a w = b w := by
  constructor
  · intro h w d t
    exact Classical.byContradiction fun ne => h w d ne t
  · intro h w d ne eq
    exact ne (h w d eq)

theorem exact_iff (D : W → Prop) (q r : W → Q) (a b : W → V) :
    (∀ w, D w → (q w ≠ r w ↔ a w ≠ b w)) ↔
    Covers D q r a b ∧ Covers D a b q r :=
  ⟨fun h => ⟨fun w d => (h w d).mpr,fun w d => (h w d).mp⟩,
   fun h w d => ⟨h.2 w d,h.1 w d⟩⟩

-- The old and new consumers can differ. Agreement is only needed on
-- reachable equal inputs, no global equality of functions is assumed.
theorem bridge (D : W → Prop) (q r : W → Q) (f g : W → Q → V) :
    Covers D q r (fun w => f w (q w)) (fun w => g w (r w)) ↔
      ∀ w, D w → q w = r w → f w (q w) = g w (q w) := by
  rw [cover_iff]
  constructor
  · intro h w d t
    simpa only [← t] using h w d t
  · intro h w d t
    simpa only [← t] using h w d t

theorem compose {D : W → Prop} {q r : W → Q} {a b : W → V} {s t : W → A}
    (h : Covers D q r a b) (k : Covers D a b s t) : Covers D q r s t :=
  fun w d diff => h w d (k w d diff)

-- An equal projected answer is sufficient for all downstream questions
-- iff the projection separates every admitted pair of full responses.
theorem allClients (D : W → Prop) (q r : W → Q) (x y : W → V) :
    (∀ f : V → Bool, Covers D q r (fun w => f (x w)) (fun w => f (y w))) ↔
      Covers D q r x y := by
  classical
  constructor
  · intro h w d ne
    let field := fun v => decide (v = x w)
    apply h field w d
    simp [field, Ne.symm ne]
  · intro h f w d ne
    exact h w d fun t => ne (congrArg f t)

theorem fixedGate (gate u v : Bool) :
    ((gate && u) ≠ (gate && v)) ↔ gate = true ∧ u ≠ v := by
  cases gate <;> cases u <;> cases v <;> decide

theorem changeGate (g h u v : Bool) :
    ((g && u) ≠ (h && v)) ↔
      (g = true ∧ u = true ∧ (h = false ∨ v = false)) ∨
      (h = true ∧ v = true ∧ (g = false ∨ u = false)) := by
  cases g <;> cases h <;> cases u <;> cases v <;> decide

-- Negative controls. A constant output can hide a changed operand.
-- A constant operand can also hide a changed consumer gate.
theorem crossed :
    ((false && true) = (false && false)) ∧ (true : Bool) ≠ false ∧
    ((true && true) ≠ (false && true)) := by decide

-- Distinct edges do not compose as Boolean XOR for three or more values.
theorem nonbinary :
    (0 : Nat) ≠ 1 ∧ (1 : Nat) ≠ 2 ∧ (0 : Nat) ≠ 2 ∧
    (0 : Nat) ≠ 1 ∧ (1 : Nat) ≠ 0 ∧ (0 : Nat) = 0 := by decide

end Channel
