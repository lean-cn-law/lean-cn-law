-- Append to Recovery.lean in the same Lean process.
-- Constraints on arbitrary functions, with no tabulation or monotonicity assumed.
def WithinBounds (f : RecoveryCase → Bool) : Prop :=
  ∀ c, (coveredByReturn .transferredOnly c = true → f c = true) ∧
       (f c = true → coveredByReturn .includeAllNonMonetary c = true)

theorem registeredBounded (r : RecoveryReading) : WithinBounds (coveredByReturn r) := by
  intro c
  cases r <;> simp [coveredByReturn] <;> grind

-- Tests on the two extremal readings are necessary and sufficient for an
-- agreed Boolean result in the entire bounded family, even if the family grows.
theorem allBoundedIff (c : RecoveryCase) (b : Bool) :
    (∀ f, WithinBounds f → f c = b) ↔
      coveredByReturn .transferredOnly c = b ∧ coveredByReturn .includeAllNonMonetary c = b := by
  constructor
  · intro h
    exact ⟨h _ (registeredBounded _), h _ (registeredBounded _)⟩
  · rintro ⟨low,high⟩ f hf
    cases b with
    | true => exact (hf c).1 low
    | false =>
        apply Bool.eq_false_iff.mpr
        intro y
        have bad := (hf c).2 y
        rw [high] at bad
        contradiction

theorem anySameResult (c : RecoveryCase) (b : Bool) :
    (∀ r, coveredByReturn r c = b) ↔ (∀ f, WithinBounds f → f c = b) := by
  constructor
  · intro h
    exact (allBoundedIff c b).2 ⟨h _, h _⟩
  · intro h r
    exact h _ (registeredBounded r)

theorem yesBoundary (c : RecoveryCase) :
    (∀ f, WithinBounds f → f c = true) ↔ (c.goods = true ∨ 0 < c.cashFen) := by
  rw [allBoundedIff]
  simp [coveredByReturn]
  grind

theorem noBoundary (c : RecoveryCase) :
    (∀ f, WithinBounds f → f c = false) ↔
    c.goods = false ∧ c.cashFen = 0 ∧ c.taxSavingFen = 0 ∧ c.qualificationOrLand = false := by
  rw [allBoundedIff]
  simp [coveredByReturn]
  grind

-- A function allowed to violate the lower bound changes a former consensus.
theorem wideningMatters :
    (∀ r, coveredByReturn r ⟨1,false,0,false⟩ = true) ∧
      ¬ WithinBounds (fun _ => false) := by
  constructor
  · intro r
    cases r <;> decide
  · intro h
    exact Bool.false_ne_true ((h ⟨1,false,0,false⟩).1 rfl)

#print axioms registeredBounded
#print axioms allBoundedIff
#print axioms anySameResult
#print axioms yesBoundary
#print axioms noBoundary
#print axioms wideningMatters
