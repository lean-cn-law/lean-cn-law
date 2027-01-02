import CnLaw.Kernel.Logic.FactStatus

namespace CnLaw.LegalModel
open CnLaw.Organization

/-- AI: A scoped object quantifier. The domain is a resolved predicate,
not missing evidence. Its body can bind another, possibly dependent, domain. -/
inductive ScopeQuantifier where
  | universal
  | existential
  deriving DecidableEq

/-- AI: Universal quantification guards the body; existential quantification
requires a witness satisfying both the domain and the body. -/
def ScopeQuantifier.holds (quantifier : ScopeQuantifier) {α : Type u}
    (domain body : α → Prop) : Prop :=
  match quantifier with
  | .universal => ∀ subject, domain subject → body subject
  | .existential => ∃ subject, domain subject ∧ body subject

/-- Evaluate the same bounded quantifier against observed domain membership.
An incomplete candidate list contributes an unknown remainder, not emptiness.
A dependent inner domain can be supplied by the body for each outer member. -/
def ScopeQuantifier.observe (quantifier : ScopeQuantifier) (candidates : List α)
    (complete : Bool) (membership body : α → FactStatus) : FactStatus :=
  match quantifier with
  | .universal =>
      (FactStatus.all (candidates.map fun member => (membership member).not.or (body member))).and
        (if complete then .established else .undetermined)
  | .existential =>
      (FactStatus.any (candidates.map fun member => (membership member).and (body member))).or
        (if complete then .negated else .undetermined)

theorem ScopeQuantifier.observe_incomplete_universal (candidates : List α)
    (membership body : α → FactStatus) :
    ScopeQuantifier.universal.observe candidates false membership body ≠ .established := by
  exact (FactStatus.and_undetermined_not_established _).1

theorem ScopeQuantifier.observe_incomplete_existential (candidates : List α)
    (membership body : α → FactStatus) :
    ScopeQuantifier.existential.observe candidates false membership body ≠ .negated := by
  simp [ScopeQuantifier.observe, FactStatus.or_eq_negated_iff]

theorem ScopeQuantifier.observe_counterexample (candidates : List α) (complete : Bool)
    (membership body : α → FactStatus) :
    ScopeQuantifier.universal.observe candidates complete membership body = .negated ↔
      ∃ member ∈ candidates, membership member = .established ∧ body member = .negated := by
  cases complete <;> simp [ScopeQuantifier.observe, FactStatus.and_eq_negated_iff,
    FactStatus.all_eq_negated_iff, FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem ScopeQuantifier.observe_witness (candidates : List α) (complete : Bool)
    (membership body : α → FactStatus) :
    ScopeQuantifier.existential.observe candidates complete membership body = .established ↔
      ∃ member ∈ candidates, membership member = .established ∧ body member = .established := by
  cases complete <;> simp [ScopeQuantifier.observe, FactStatus.or_eq_established_iff,
    FactStatus.any_eq_established_iff, FactStatus.and_eq_established_iff]

theorem ScopeQuantifier.observe_complete_iff (quantifier : ScopeQuantifier)
    (candidates : List α) (domain body : α → Bool)
    (covers : ∀ member, domain member = true → member ∈ candidates) :
    quantifier.observe candidates true (FactStatus.ofBool ∘ domain) (FactStatus.ofBool ∘ body) =
      .established ↔ quantifier.holds (fun member => domain member = true) (fun member => body member = true) := by
  cases quantifier
  · simp only [ScopeQuantifier.observe, ite_true, FactStatus.and_established,
      FactStatus.all_eq_established_iff, List.forall_mem_map, Function.comp_apply,
      FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
      FactStatus.ofBool_eq_negated_iff, FactStatus.ofBool_eq_established_iff, ScopeQuantifier.holds]
    constructor
    · intro h member hm
      exact (h member (covers member hm)).resolve_left (by simp [hm])
    · intro h member _
      cases hm : domain member
      · exact Or.inl rfl
      · exact Or.inr (h member hm)
  · rw [ScopeQuantifier.observe_witness]
    simp only [Function.comp_apply, FactStatus.ofBool_eq_established_iff, ScopeQuantifier.holds]
    constructor
    · rintro ⟨member, _, hd, hb⟩
      exact ⟨member, hd, hb⟩
    · rintro ⟨member, hd, hb⟩
      exact ⟨member, covers member hd, hd, hb⟩

end CnLaw.LegalModel
