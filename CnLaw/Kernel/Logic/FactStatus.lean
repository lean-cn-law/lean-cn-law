/-! Three-valued evidence logic shared by all legal objects and rules. -/
namespace CnLaw.Organization

/-! ## 1. Three-Valued Epistemic Logic -/

/-- Three-valued truth status for factual or legal conditions.
`undetermined` preserves unverified facts and matters awaiting competent-authority ruling
instead of forcing a premature boolean assumption. -/
inductive FactStatus where
  | established
  | negated
  | undetermined
  deriving DecidableEq, Repr, Inhabited

namespace FactStatus

def ofBool : Bool → FactStatus
  | true => .established
  | false => .negated

/-- Strong Kleene conjunction: `negated` dominates `undetermined`. -/
def and : FactStatus → FactStatus → FactStatus
  | .negated, _ => .negated
  | _, .negated => .negated
  | .established, .established => .established
  | _, _ => .undetermined

/-- Strong Kleene disjunction: `established` dominates `undetermined`. -/
def or : FactStatus → FactStatus → FactStatus
  | .established, _ => .established
  | _, .established => .established
  | .negated, .negated => .negated
  | _, _ => .undetermined

/-- Strong Kleene negation. -/
def not : FactStatus → FactStatus
  | .established => .negated
  | .negated => .established
  | .undetermined => .undetermined

def all : List FactStatus → FactStatus
  | [] => .established
  | x :: xs => and x (all xs)

/-- Strong Kleene n-ary disjunction: `established` dominates `undetermined`. -/
def any : List FactStatus → FactStatus
  | [] => .negated
  | x :: xs => or x (any xs)

/-- An established conjunct supplies no additional factual evidence or restriction. -/
theorem established_and (a : FactStatus) : and .established a = a := by
  cases a <;> rfl

theorem and_established (a : FactStatus) : and a .established = a := by
  cases a <;> rfl

theorem negated_and (a : FactStatus) : and .negated a = .negated := by
  cases a <;> rfl

theorem and_negated (a : FactStatus) : and a .negated = .negated := by
  cases a <;> rfl

theorem negated_or (a : FactStatus) : or .negated a = a := by
  cases a <;> rfl

theorem or_negated (a : FactStatus) : or a .negated = a := by
  cases a <;> rfl

theorem established_or (a : FactStatus) : or .established a = .established := by
  cases a <;> rfl

theorem or_established (a : FactStatus) : or a .established = .established := by
  cases a <;> rfl

theorem not_not (a : FactStatus) : a.not.not = a := by
  cases a <;> rfl

theorem ofBool_eq_established_iff (b : Bool) :
    ofBool b = .established ↔ b = true := by
  cases b <;> decide

theorem ofBool_eq_negated_iff (b : Bool) :
    ofBool b = .negated ↔ b = false := by
  cases b <;> decide

theorem ofBool_ne_undetermined (b : Bool) :
    ofBool b ≠ .undetermined := by
  cases b <;> decide

theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

theorem not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

theorem not_eq_undetermined_iff (a : FactStatus) :
    a.not = .undetermined ↔ a = .undetermined := by
  cases a <;> decide

theorem and_eq_established_iff (a b : FactStatus) :
    and a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem and_eq_negated_iff (a b : FactStatus) :
    and a b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

theorem and_eq_undetermined_iff (a b : FactStatus) :
    and a b = .undetermined ↔
      (a = .undetermined ∧ b ≠ .negated) ∨ (a ≠ .negated ∧ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem and_undetermined_not_established (a : FactStatus) :
    and a .undetermined ≠ .established ∧ and .undetermined a ≠ .established := by
  cases a <;> decide

theorem or_eq_established_iff (a b : FactStatus) :
    or a b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem or_eq_negated_iff (a b : FactStatus) :
    or a b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem or_eq_undetermined_iff (a b : FactStatus) :
    or a b = .undetermined ↔
      (a = .undetermined ∧ b ≠ .established) ∨ (a ≠ .established ∧ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem all_eq_established_iff : ∀ (xs : List FactStatus),
    all xs = .established ↔ ∀ x ∈ xs, x = .established
  | [] => by simp [all]
  | x :: xs => by
    simp only [all, and_eq_established_iff, List.mem_cons, forall_eq_or_imp]
    rw [all_eq_established_iff xs]

theorem all_eq_negated_iff : ∀ (xs : List FactStatus),
    all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [all]
  | x :: xs => by
    simp only [all, and_eq_negated_iff, List.mem_cons, exists_eq_or_imp]
    rw [all_eq_negated_iff xs]

theorem all_eq_undetermined_iff (xs : List FactStatus) :
    all xs = .undetermined ↔
      (∀ x ∈ xs, x ≠ .negated) ∧ ∃ x ∈ xs, x = .undetermined := by
  induction xs with
  | nil => simp [all]
  | cons x xs ih =>
    simp only [all, and_eq_undetermined_iff, Ne, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp,
      all_eq_negated_iff]
    rw [ih]
    cases x <;> constructor
    · intro h
      rcases h with ⟨h1, _⟩ | ⟨_, h2, h3⟩
      · cases h1
      · exact ⟨⟨by decide, h2⟩, Or.inr h3⟩
    · intro h
      rcases h with ⟨⟨_, h2⟩, h3 | h4⟩
      · cases h3
      · exact Or.inr ⟨by decide, h2, h4⟩
    · intro h
      rcases h with ⟨h1, _⟩ | ⟨h2, _⟩
      · cases h1
      · exact (h2 rfl).elim
    · intro h
      exact (h.1.1 rfl).elim
    · intro h
      rcases h with ⟨_, hno⟩ | ⟨_, h2, _⟩
      · exact ⟨⟨by decide, fun y hy hneg => hno ⟨y, hy, hneg⟩⟩, Or.inl rfl⟩
      · exact ⟨⟨by decide, h2⟩, Or.inl rfl⟩
    · intro h
      exact Or.inl ⟨rfl, fun ⟨y, hy, hneg⟩ => h.1.2 y hy hneg⟩

theorem any_eq_established_iff : ∀ (xs : List FactStatus),
    any xs = .established ↔ ∃ x ∈ xs, x = .established
  | [] => by simp [any]
  | x :: xs => by
    simp only [any, or_eq_established_iff, List.mem_cons, exists_eq_or_imp]
    rw [any_eq_established_iff xs]

theorem any_eq_negated_iff : ∀ (xs : List FactStatus),
    any xs = .negated ↔ ∀ x ∈ xs, x = .negated
  | [] => by simp [any]
  | x :: xs => by
    simp only [any, or_eq_negated_iff, List.mem_cons, forall_eq_or_imp]
    rw [any_eq_negated_iff xs]

theorem any_eq_undetermined_iff (xs : List FactStatus) :
    any xs = .undetermined ↔
      (∀ x ∈ xs, x ≠ .established) ∧ ∃ x ∈ xs, x = .undetermined := by
  induction xs with
  | nil => simp [any]
  | cons x xs ih =>
    simp only [any, or_eq_undetermined_iff, Ne, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp,
      any_eq_established_iff]
    rw [ih]
    cases x <;> constructor
    · intro h
      rcases h with ⟨h1, _⟩ | ⟨h2, _⟩
      · cases h1
      · exact (h2 rfl).elim
    · intro h
      exact (h.1.1 rfl).elim
    · intro h
      rcases h with ⟨h1, _⟩ | ⟨_, h2, h3⟩
      · cases h1
      · exact ⟨⟨by decide, h2⟩, Or.inr h3⟩
    · intro h
      rcases h with ⟨⟨_, h2⟩, h3 | h4⟩
      · cases h3
      · exact Or.inr ⟨by decide, h2, h4⟩
    · intro h
      rcases h with ⟨_, hno⟩ | ⟨_, h2, _⟩
      · exact ⟨⟨by decide, fun y hy hest => hno ⟨y, hy, hest⟩⟩, Or.inl rfl⟩
      · exact ⟨⟨by decide, h2⟩, Or.inl rfl⟩
    · intro h
      exact Or.inl ⟨rfl, fun ⟨y, hy, hest⟩ => h.1.2 y hy hest⟩

/-- Three-valued exhaustiveness: a `FactStatus` is `undetermined` iff neither `established` nor `negated`. -/
theorem eq_undetermined_iff_not_established_and_not_negated (s : FactStatus) :
    s = .undetermined ↔ s ≠ .established ∧ s ≠ .negated := by
  cases s <;> decide

/-- Derives the `undetermined` characterization automatically from `established` and `negated` characterizations. -/
theorem eq_undetermined_iff_of_established_negated {s : FactStatus} {P Q : Prop}
    (hEst : s = .established ↔ P) (hNeg : s = .negated ↔ Q) :
    s = .undetermined ↔ ¬ P ∧ ¬ Q := by
  simp only [eq_undetermined_iff_not_established_and_not_negated, Ne, hEst, hNeg]

/-- Two `FactStatus` values are equal iff they agree on both `established` and `negated`
(proving only `established` leaves `negated` and `undetermined` indistinguishable). -/
theorem eq_iff_established_and_negated (a b : FactStatus) :
    a = b ↔ (a = .established ↔ b = .established) ∧ (a = .negated ↔ b = .negated) := by
  cases a <;> cases b <;> decide

end FactStatus

end CnLaw.Organization
