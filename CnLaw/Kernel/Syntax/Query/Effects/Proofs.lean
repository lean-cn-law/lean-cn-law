import CnLaw.Kernel.Syntax.Query.Effects

/-! Correctness of the shared action-consequence evaluator. -/

namespace CnLaw.Syntax.RelationClaims
open CnLaw.Organization

private theorem foldStatuses_or_second (rows : List (FactStatus × FactStatus))
    (init : FactStatus × FactStatus) :
    (rows.foldl (fun summary row => (summary.1.or row.1, summary.2.or row.2)) init).2 = .established ↔
      init.2 = .established ∨ ∃ row ∈ rows, row.2 = .established := by
  induction rows generalizing init with
  | nil => simp
  | cons row rest ih =>
    rw [List.foldl_cons, ih, FactStatus.or_eq_established_iff]
    simp only [List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨candidate, member, status⟩)
      · exact Or.inl h
      · exact Or.inr ⟨row, Or.inl rfl, h⟩
      · exact Or.inr ⟨candidate, Or.inr member, status⟩
    · rintro (h | ⟨candidate, rfl | member, status⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr status)
      · exact Or.inr ⟨candidate, member, status⟩

/-- A disjunctive authorization produces an established consequence exactly
when the *same* controlled action is authorized and performed. -/
theorem actionStatuses_or_exercised_iff {Action : Type} (actions : List Action)
    (applies performed : Action → FactStatus) :
    (actionStatuses actions FactStatus.or FactStatus.and applies performed).2 = .established ↔
      ∃ action ∈ actions, applies action = .established ∧ performed action = .established := by
  cases actions with
  | nil => simp [actionStatuses]
  | cons action rest =>
    simp only [actionStatuses, List.map_cons]
    rw [foldStatuses_or_second, FactStatus.and_eq_established_iff]
    simp only [List.mem_cons, List.mem_map]
    constructor
    · rintro (h | ⟨row, ⟨candidate, member, rfl⟩, status⟩)
      · exact ⟨action, Or.inl rfl, h⟩
      · exact ⟨candidate, Or.inr member, (FactStatus.and_eq_established_iff _ _).mp status⟩
    · rintro ⟨candidate, rfl | member, status⟩
      · exact Or.inl status
      · exact Or.inr ⟨(applies candidate, (applies candidate).and (performed candidate)),
          ⟨candidate, member, rfl⟩, (FactStatus.and_eq_established_iff _ _).mpr status⟩
private theorem foldStatuses_or_second_negated (rows : List (FactStatus × FactStatus))
    (init : FactStatus × FactStatus) :
    (rows.foldl (fun summary row => (summary.1.or row.1, summary.2.or row.2)) init).2 = .negated ↔
      init.2 = .negated ∧ ∀ row ∈ rows, row.2 = .negated := by
  induction rows generalizing init with
  | nil => simp
  | cons row rest ih =>
    rw [List.foldl_cons, ih, FactStatus.or_eq_negated_iff]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      refine ⟨h₁, ?_⟩
      intro candidate member
      rcases List.mem_cons.mp member with rfl | member
      · exact h₂
      · exact h₃ candidate member
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨h₁, h₂ row (by simp)⟩, fun candidate member => h₂ candidate (List.mem_cons_of_mem _ member)⟩

/-- A disjunctive consequence is negated precisely when every branch has
negative authorization or negative performance evidence. -/
theorem actionStatuses_or_exercised_negated_iff {Action : Type} (actions : List Action)
    (applies performed : Action → FactStatus) :
    (actionStatuses actions FactStatus.or FactStatus.and applies performed).2 = .negated ↔
      ∀ action ∈ actions, applies action = .negated ∨ performed action = .negated := by
  cases actions with
  | nil => simp [actionStatuses]
  | cons action rest =>
    simp only [actionStatuses, List.map_cons]
    rw [foldStatuses_or_second_negated, FactStatus.and_eq_negated_iff]
    constructor
    · rintro ⟨first, others⟩ candidate member
      rcases List.mem_cons.mp member with rfl | member
      · exact first
      · exact (FactStatus.and_eq_negated_iff _ _).mp (others _ (List.mem_map.mpr ⟨candidate, member, rfl⟩))
    · intro all
      refine ⟨all action (by simp), ?_⟩
      intro row member
      obtain ⟨candidate, h, rfl⟩ := List.mem_map.mp member
      exact (FactStatus.and_eq_negated_iff _ _).mpr (all candidate (List.mem_cons_of_mem _ h))

/-- Otherwise an unknown observation stays unknown; absence of a proved
exercise is not by itself proof of non-exercise. -/
theorem actionStatuses_or_exercised_undetermined_iff {Action : Type} (actions : List Action)
    (applies performed : Action → FactStatus) :
    (actionStatuses actions FactStatus.or FactStatus.and applies performed).2 = .undetermined ↔
      (¬ ∃ action ∈ actions, applies action = .established ∧ performed action = .established) ∧
      ¬ (∀ action ∈ actions, applies action = .negated ∨ performed action = .negated) := by
  simp only [FactStatus.eq_undetermined_iff_not_established_and_not_negated, ne_eq,
    actionStatuses_or_exercised_iff, actionStatuses_or_exercised_negated_iff]
end CnLaw.Syntax.RelationClaims
