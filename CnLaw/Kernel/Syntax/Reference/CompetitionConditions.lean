import CnLaw.Kernel.Syntax.Reference.Competition
import CnLaw.Kernel.Normative.Conditions
import CnLaw.Kernel.Logic.Quantifier
import CnLaw.Kernel.Quantitative.VotingThreshold

/-! Generic decisive-status comparisons. Use the existing legal condition
algebra and existing typed competition certificate; no parallel evaluator. -/
namespace CnLaw.Syntax.NodeCompetition
open CnLaw.Organization CnLaw.LegalModel

/-- Preserve the distinction between a known negative and an unresolved
answer. The two arms are precisely the two Boolean-opposite orientations. -/
def KnownOpposite (a b : FactStatus) : Prop :=
  (a = .established ∧ b = .negated) ∨ (a = .negated ∧ b = .established)

theorem knownOpposite_iff (a b : FactStatus) : KnownOpposite a b ↔
    ∃ answer : Bool, a = FactStatus.ofBool answer ∧ b = FactStatus.ofBool (!answer) := by
  constructor
  · intro h
    rcases h with h | h
    · exact ⟨true,h.1,h.2⟩
    · exact ⟨false,h.1,h.2⟩
  · rintro ⟨answer,ha,hb⟩
    cases answer
    · exact Or.inr ⟨ha,hb⟩
    · exact Or.inl ⟨ha,hb⟩

theorem and_opposite_iff (p q : FactStatus) :
    KnownOpposite p (p.and q) ↔ p = .established ∧ q = .negated := by
  unfold KnownOpposite
  cases p <;> cases q <;> decide

theorem or_opposite_iff (p q : FactStatus) :
    KnownOpposite p (p.or q) ↔ p = .negated ∧ q = .established := by
  unfold KnownOpposite
  cases p <;> cases q <;> decide

theorem exception_opposite_iff (p q : FactStatus) :
    KnownOpposite p (p.and q.not) ↔ p = .established ∧ q = .established := by
  unfold KnownOpposite
  cases p <;> cases q <;> decide

theorem not_opposite_iff (p : FactStatus) :
    KnownOpposite p p.not ↔ p ≠ .undetermined := by
  unfold KnownOpposite
  cases p <;> decide

/-- P implies Q (or at least Q cannot be disproved when P is established)
precludes a decisive P vs P∧Q difference. Unknown is not a disproof. -/
theorem no_conjunction_opposition_of_implication (p q : FactStatus)
    (implies : p = .established → q ≠ .negated) : ¬ KnownOpposite p (p.and q) := by
  intro h
  have both := (and_opposite_iff p q).mp h
  exact implies both.1 both.2

/-- Both plans use *the same* lawful facts. This theorem is an exact
characterization of the existing runtime `sameCase` combinator. -/
theorem compiled_refinement_opposite_iff (p q : CompiledCondition Facts) (facts : Facts) :
    KnownOpposite (p.evaluate facts) ((p.sameCase FactStatus.and q).evaluate facts) ↔
      p.evaluate facts = .established ∧ q.evaluate facts = .negated :=
  and_opposite_iff (p.evaluate facts) (q.evaluate facts)

theorem assessment_exception_opposite_iff (p q : ConditionAssessment) :
    KnownOpposite p.status (ConditionAssessment.withException p q).status ↔
      p.status = .established ∧ q.status = .established := by
  rw [ConditionAssessment.exception_status]
  exact exception_opposite_iff p.status q.status

/-- The existing executable status evaluator becomes the existing semantic
candidate. `applicable` must validate the real case, governing source,
reading/context and effective time; it must not simply be the answer `P`.
In particular, an undetermined answer cannot satisfy `known`. -/
def Candidate.ofStatus (key : Lean.Name) (applicable : Facts → Instant → Prop)
    (status : Facts → Instant → FactStatus) : Candidate Facts Instant Bool :=
  ⟨key,applicable,fun facts instant answer => status facts instant = FactStatus.ofBool answer,
    fun facts instant a b ha hb => by
      cases a <;> cases b <;> simp_all [FactStatus.ofBool]⟩

/-- Status uncertainty cannot prove either known Boolean answer, even if
the selected reading is otherwise applicable. -/
theorem Candidate.ofStatus_unknown_not_known (key : Lean.Name)
    (applicable : Facts → Instant → Prop) (status : Facts → Instant → FactStatus)
    (facts : Facts) (instant : Instant) (answer : Bool)
    (unknown : status facts instant = .undetermined) :
    ¬ (Candidate.ofStatus key applicable status).known facts instant answer := by
  cases answer <;> simp [Candidate.ofStatus,unknown,FactStatus.ofBool]

/-- The existential and universal readings differ on the same actual bounded
domain if a positive witness and a counterexample are *both* observed.
This remains sound for incomplete domains, because both decisive witnesses
are present. An incomplete list alone never supplies their absence. -/
theorem quantified_opposition_of_witnesses (members : List α) (complete : Bool)
    (membership body : α → FactStatus)
    (yes : ∃ x ∈ members, membership x = .established ∧ body x = .established)
    (no : ∃ x ∈ members, membership x = .established ∧ body x = .negated) :
    KnownOpposite (ScopeQuantifier.existential.observe members complete membership body)
      (ScopeQuantifier.universal.observe members complete membership body) :=
  Or.inl ⟨(ScopeQuantifier.observe_witness members complete membership body).mpr yes,
    (ScopeQuantifier.observe_counterexample members complete membership body).mpr no⟩

/-- Inclusive versus strict bounds differ only at the actual boundary.
As with a ratio, matching legal units and the observed quantity belong to
the source-bound candidate, not this arithmetic theorem. -/
theorem inclusive_strict_boundary_iff (quantity bound : Nat) :
    KnownOpposite (FactStatus.ofBool ((NumericComparison.ge : NumericComparison false false).test quantity bound))
      (FactStatus.ofBool ((NumericComparison.gt : NumericComparison false false).test quantity bound)) ↔
        quantity = bound := by
  simp [KnownOpposite,NumericComparison.test,FactStatus.ofBool_eq_established_iff,
    FactStatus.ofBool_eq_negated_iff] <;> omega

section RatioCutpoints
open CnLaw.VotingThreshold

private theorem ratioBelowCutpoint (t : RatioThreshold) (count base : Nat) (den : 0 < t.den) :
    t.meets count base = false ↔ count < t.minRequired base := by
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro le
    have trueAnswer := (meets_iff_ge_minRequired t count base den).mpr le
    rw [h] at trueAnswer
    cases trueAnswer
  · intro lt
    cases answer : t.meets count base with
    | false => rfl
    | true => exact ((Nat.not_le_of_lt lt)
        ((meets_iff_ge_minRequired t count base den).mp answer)).elim

/-- Exact same-count/same-population arithmetic separation interval.
Identical integer cutpoints at a given actual denominator have no
opposition even if the statutory fractions were spelled differently. -/
theorem ratio_competition_iff (a b : RatioThreshold) (count base : Nat)
    (denA : 0 < a.den) (denB : 0 < b.den) :
    KnownOpposite (FactStatus.ofBool (a.meets count base)) (FactStatus.ofBool (b.meets count base)) ↔
      (a.minRequired base ≤ count ∧ count < b.minRequired base) ∨
      (b.minRequired base ≤ count ∧ count < a.minRequired base) := by
  simp only [KnownOpposite,FactStatus.ofBool_eq_established_iff,FactStatus.ofBool_eq_negated_iff,
    meets_iff_ge_minRequired a count base denA,meets_iff_ge_minRequired b count base denB,
    ratioBelowCutpoint a count base denA,ratioBelowCutpoint b count base denB]
  exact or_congr Iff.rfl and_comm

theorem ratio_same_cutpoint_no_competition (a b : RatioThreshold) (count base : Nat)
    (denA : 0 < a.den) (denB : 0 < b.den)
    (same : a.minRequired base = b.minRequired base) :
    ¬ KnownOpposite (FactStatus.ofBool (a.meets count base)) (FactStatus.ofBool (b.meets count base)) := by
  rw [ratio_competition_iff a b count base denA denB,same]
  omega

end RatioCutpoints

open CnLaw.VotingThreshold in
/-- The smaller exact minimum is a constructive witness, *when* the two
readings use the same actually admitted count and denominator population.
The caller still needs valid source thresholds and overlapping applicability,
not merely syntactically different numbers or incomparable units. -/
theorem ratio_cutpoint_opposition (weaker stronger : RatioThreshold) (base : Nat)
    (weakDen : 0 < weaker.den) (strongDen : 0 < stronger.den)
    (positiveBase : 0 < base)
    (within : weaker.minRequired base ≤ base)
    (gap : weaker.minRequired base < stronger.minRequired base) :
    ∃ count ≤ base, 0 < base ∧ KnownOpposite (FactStatus.ofBool (weaker.meets count base))
      (FactStatus.ofBool (stronger.meets count base)) := by
  let count := weaker.minRequired base
  have weak : weaker.meets count base = true :=
    (meets_iff_ge_minRequired weaker count base weakDen).mpr (Nat.le_refl count)
  have strong : stronger.meets count base = false := by
    cases h : stronger.meets count base with
    | false => rfl
    | true => exact ((Nat.not_le_of_lt gap)
        ((meets_iff_ge_minRequired stronger count base strongDen).mp h)).elim
  exact ⟨count,within,positiveBase,Or.inl ⟨by simp [weak, FactStatus.ofBool], by simp [strong, FactStatus.ofBool]⟩⟩

end CnLaw.Syntax.NodeCompetition
