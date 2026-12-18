-- Isolated excerpt from Shinyeiceblue, PR 2560 at 78bc57e07e683e52985091aa126f951bdb9fad3d.
-- CnLaw/Semantics/Social/Science/BenefitRecovery.lean. Only the two types and coveredByReturn.
-- The following tab and theorems are separate mathematical experiments.
structure RecoveryCase where
  cashFen : Nat
  goods : Bool
  taxSavingFen : Nat
  qualificationOrLand : Bool
  deriving DecidableEq, Repr
inductive RecoveryReading where
  | transferredOnly
  | includeTax
  | includeAllNonMonetary
  deriving DecidableEq, Repr
def coveredByReturn (r : RecoveryReading) (c : RecoveryCase) : Bool :=
  match r with
  | .transferredOnly => c.goods || decide (0 < c.cashFen)
  | .includeTax => c.goods || decide (0 < c.cashFen) || decide (0 < c.taxSavingFen)
  | .includeAllNonMonetary =>
    c.goods || decide (0 < c.cashFen) || decide (0 < c.taxSavingFen) || c.qualificationOrLand

def tab (t q z : Bool) : Bool → Bool → Bool
  | false, false => false
  | true, false => t
  | false, true => q
  | true, true => z
theorem represent (f : Bool → Bool → Bool) (zero : f false false = false) (a b : Bool) :
    f a b = tab (f true false) (f false true) (f true true) a b := by
  cases a <;> cases b <;> first | exact zero | rfl
def listed (t q z : Bool) : Prop :=
  (∀ a b : Bool, tab t q z a b = false) ∨ (∀ a b : Bool, tab t q z a b = a) ∨
  (∀ a b : Bool, tab t q z a b = (a || b))
theorem characterize (t q z : Bool) :
    listed t q z ↔ ((q = true → t = true) ∧ z = (t || q)) := by
  unfold listed
  cases t <;> cases q <;> cases z <;> decide
theorem hidden :
    (∀ a b : Bool, a ≠ b → (a && b) = false) ∧
    (true && true) ≠ false ∧ ¬ listed false false true := by
  unfold listed
  decide
theorem jointNeeded :
    (∀ a b : Bool, tab false false false a b = tab false false true a b ↔ ¬ (a = true ∧ b = true)) := by
  decide
#print axioms represent
#print axioms characterize
#print axioms hidden
#print axioms jointNeeded

def classify (t q z goods : Bool) (cash tax : Nat) (qual : Bool) : Bool :=
  goods || decide (0 < cash) || tab t q z (decide (0 < tax)) qual
def allListed (t q z : Bool) :=
  (∀ (g : Bool) (c d : Nat) (p : Bool), classify t q z g c d p = (g || decide (0 < c))) ∨
  (∀ (g : Bool) (c d : Nat) (p : Bool), classify t q z g c d p = (g || decide (0 < c) || decide (0 < d))) ∨
  (∀ (g : Bool) (c d : Nat) (p : Bool), classify t q z g c d p = (g || decide (0 < c) || decide (0 < d) || p))
theorem listedAll (t q z : Bool) :
    allListed t q z ↔ ((q = true → t = true) ∧ z = (t || q)) := by
  rw [← characterize]
  constructor
  · intro h
    rcases h with ha|hb|hc
    · left; intro a b; cases a
      · exact ha false 0 0 b
      · exact ha false 0 1 b
    · right; left; intro a b; cases a
      · exact hb false 0 0 b
      · exact hb false 0 1 b
    · right; right; intro a b; cases a
      · exact hc false 0 0 b
      · exact hc false 0 1 b
  · intro h
    rcases h with ha|hb|hc
    · left; intro g c d p; simp [classify, ha]
    · right; left; intro g c d p; simp [classify, hb]
    · right; right; intro g c d p; simp [classify, hc, Bool.or_assoc]
#print axioms listedAll

theorem originalEquivalent (t q z : Bool) :
    (∃ r, ∀ c : RecoveryCase, coveredByReturn r c =
      classify t q z c.goods c.cashFen c.taxSavingFen c.qualificationOrLand) ↔
      ((q = true → t = true) ∧ z = (t || q)) := by
  rw [← listedAll]
  constructor
  · rintro ⟨r,h⟩
    cases r with
    | transferredOnly => exact Or.inl (fun g c d p => (h ⟨c,g,d,p⟩).symm)
    | includeTax => exact Or.inr (Or.inl (fun g c d p => (h ⟨c,g,d,p⟩).symm))
    | includeAllNonMonetary => exact Or.inr (Or.inr (fun g c d p => (h ⟨c,g,d,p⟩).symm))
  · rintro (ha|hb|hc)
    · exact ⟨.transferredOnly, fun _ => (ha _ _ _ _).symm⟩
    · exact ⟨.includeTax, fun _ => (hb _ _ _ _).symm⟩
    · exact ⟨.includeAllNonMonetary, fun _ => (hc _ _ _ _).symm⟩
#print axioms originalEquivalent

theorem outcomeCovered (t q z : Bool) (c : RecoveryCase) :
    ∃ r, coveredByReturn r c = classify t q z c.goods c.cashFen c.taxSavingFen c.qualificationOrLand := by
  by_cases h : tab t q z (decide (0 < c.taxSavingFen)) c.qualificationOrLand = true
  · have u : (decide (0 < c.taxSavingFen) || c.qualificationOrLand) = true := by
      generalize decide (0 < c.taxSavingFen) = a at *
      generalize c.qualificationOrLand = b at *
      cases a <;> cases b <;> first | rfl | contradiction
    exact ⟨.includeAllNonMonetary, by simp only [coveredByReturn, classify, h, Bool.or_assoc, u]⟩
  · exact ⟨.transferredOnly, by simp [coveredByReturn, classify, Bool.eq_false_iff.mpr h]⟩
theorem notUniform :
    ¬ ∃ r, ∀ c : RecoveryCase, coveredByReturn r c =
      classify false false true c.goods c.cashFen c.taxSavingFen c.qualificationOrLand := by
  rw [originalEquivalent]
  decide
#print axioms outcomeCovered
#print axioms notUniform
