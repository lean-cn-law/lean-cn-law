import Std
import CnLaw.Kernel.Interpretation

/-!
# PropertyUserReference

最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释
第4条，2020-12-23修正，2021-01-01施行。

Source:
https://www.court.gov.cn/zixun/xiangqing/282621.html

Corpus: corpus/property_service_interp.md

S1: distinguish owners, tenants, borrowers, other property users
    and persons outside the user category.

S2: distinguish violation, causal connection, eligibility for
    reference and the court's actual decision.

Neither debt transfer nor joint liability follows automatically
from eligibility or actual reference under Article 4.
-/

namespace CnLaw.Semantics.PropertyUserReference

/-- Established, disproved and unresolved facts. -/
inductive Fact where
  | yes
  | no
  | unknown
  deriving DecidableEq, Repr

/-- A confirmed negative defeats a conjunction. -/
def both : Fact → Fact → Fact
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

/-- A confirmed positive establishes a disjunction. -/
def either : Fact → Fact → Fact
  | .yes, _ => .yes
  | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown

private theorem both_yes_iff (a b : Fact) :
    both a b = .yes ↔
      a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> simp [both]

private theorem both_no_iff (a b : Fact) :
    both a b = .no ↔
      a = .no ∨ b = .no := by
  cases a <;> cases b <;> simp [both]

private theorem either_yes_iff (a b : Fact) :
    either a b = .yes ↔
      a = .yes ∨ b = .yes := by
  cases a <;> cases b <;> simp [either]

private theorem either_no_iff (a b : Fact) :
    either a b = .no ↔
      a = .no ∧ b = .no := by
  cases a <;> cases b <;> simp [either]

private theorem fact_unknown_iff (f : Fact) :
    f = .unknown ↔
      ¬ (f = .yes) ∧ ¬ (f = .no) := by
  cases f <;> simp

/-! ## S1: identity and scope -/

/-- Role relative to the property and conduct in dispute.
An owner of another property is not thereby an owner here. -/
inductive Role where
  | owner
  | tenant
  | borrower
  | otherUser
  | nonUser
  | unknown
  deriving DecidableEq, Repr

/-- This gate concerns Article 4 reference only.
A negative result does not exclude direct owner rules,
tort liability or another independent legal route. -/
def roleGate : Role → Fact
  | .tenant => .yes
  | .borrower => .yes
  | .otherUser => .yes
  | .owner => .no
  | .nonUser => .no
  | .unknown => .unknown

theorem user_role_iff (r : Role) :
    roleGate r = .yes ↔
      r = .tenant ∨
      r = .borrower ∨
      r = .otherUser := by
  cases r <;> simp [roleGate]

theorem excluded_role_iff (r : Role) :
    roleGate r = .no ↔
      r = .owner ∨ r = .nonUser := by
  cases r <;> simp [roleGate]

theorem unknown_role_iff (r : Role) :
    roleGate r = .unknown ↔
      r = .unknown := by
  cases r <;> simp [roleGate]

/-! ## S2: violation, causation and judicial discretion -/

/-- Alternative readings of the conjunction between
contractual and normative violations.

Neither candidate is represented as an authoritative
resolution of the interpretive question. -/
inductive Reading where
  | inclusive
  | cumulative
  deriving DecidableEq, Repr

structure CaseFacts where
  role : Role

  /-- Applicability of the revised text, externally established.
  This is not inferred solely from the date of litigation. -/
  versionApplicable : Fact

  /-- All four violation facts concern the same disputed conduct,
  and presuppose the applicability of the relevant obligation. -/
  contractViolation : Fact
  lawViolation : Fact
  regulationViolation : Fact
  covenantViolation : Fact

  /-- Whether that conduct caused the property service dispute.
  Not merely the existence of an unrelated dispute. -/
  causedDispute : Fact

  deriving DecidableEq, Repr

def normViolation (c : CaseFacts) : Fact :=
  either c.lawViolation
    (either c.regulationViolation c.covenantViolation)

def violation (reading : Reading) (c : CaseFacts) : Fact :=
  match reading with
  | .inclusive =>
      either c.contractViolation (normViolation c)
  | .cumulative =>
      both c.contractViolation (normViolation c)

/-- Positive evidence establishes permission to consider
reference, not mandatory reference or substantive liability. -/
def eligibility (reading : Reading) (c : CaseFacts) : Fact :=
  both (roleGate c.role)
    (both c.versionApplicable
      (both (violation reading c) c.causedDispute))

theorem inclusive_violation_iff (c : CaseFacts) :
    violation .inclusive c = .yes ↔
      c.contractViolation = .yes ∨
      c.lawViolation = .yes ∨
      c.regulationViolation = .yes ∨
      c.covenantViolation = .yes := by
  simp only [violation, normViolation, either_yes_iff]

theorem cumulative_violation_iff (c : CaseFacts) :
    violation .cumulative c = .yes ↔
      c.contractViolation = .yes ∧
        (c.lawViolation = .yes ∨
         c.regulationViolation = .yes ∨
         c.covenantViolation = .yes) := by
  simp only [
    violation, normViolation,
    both_yes_iff, either_yes_iff
  ]

theorem inclusive_violation_excluded_iff (c : CaseFacts) :
    violation .inclusive c = .no ↔
      c.contractViolation = .no ∧
      c.lawViolation = .no ∧
      c.regulationViolation = .no ∧
      c.covenantViolation = .no := by
  simp only [violation, normViolation, either_no_iff]

/-- Representative theorem for Article 4 registration. -/
theorem reference_eligible_iff
    (reading : Reading) (c : CaseFacts) :
    eligibility reading c = .yes ↔
      roleGate c.role = .yes ∧
      c.versionApplicable = .yes ∧
      violation reading c = .yes ∧
      c.causedDispute = .yes := by
  simp only [eligibility, both_yes_iff]

theorem reference_excluded_iff
    (reading : Reading) (c : CaseFacts) :
    eligibility reading c = .no ↔
      roleGate c.role = .no ∨
      c.versionApplicable = .no ∨
      violation reading c = .no ∨
      c.causedDispute = .no := by
  simp only [eligibility, both_no_iff]

theorem reference_pending_iff
    (reading : Reading) (c : CaseFacts) :
    eligibility reading c = .unknown ↔
      ¬ (roleGate c.role = .yes ∧
         c.versionApplicable = .yes ∧
         violation reading c = .yes ∧
         c.causedDispute = .yes) ∧
      ¬ (roleGate c.role = .no ∨
         c.versionApplicable = .no ∨
         violation reading c = .no ∨
         c.causedDispute = .no) := by
  rw [
    fact_unknown_iff,
    reference_eligible_iff,
    reference_excluded_iff
  ]

/-- Both readings agree that an established cumulative
violation is sufficient for the inclusive violation gate. -/
theorem cumulative_implies_inclusive
    (c : CaseFacts)
    (h : eligibility .cumulative c = .yes) :
    eligibility .inclusive c = .yes := by
  rcases (reference_eligible_iff .cumulative c).mp h with
    ⟨hr, hv, hb, hk⟩
  have hc := (cumulative_violation_iff c).mp hb
  have hi : violation .inclusive c = .yes :=
    (inclusive_violation_iff c).mpr (Or.inl hc.1)
  exact (reference_eligible_iff .inclusive c).mpr
    ⟨hr, hv, hi, hk⟩

/-- Explicitly distinguish eligibility and recorded judicial
choice. A recorded choice cannot override a failed or
unresolved eligibility gate in this model. -/
inductive Disposition where
  | unavailable
  | pendingEligibility
  | pendingChoice
  | referred
  | notReferred
  deriving DecidableEq, Repr

/-- choice=yes: court elects reference;
choice=no: court elects not to reference;
choice=unknown: choice has not been established.

No substantive outcome of the referenced rule is inferred. -/
def disposition
    (reading : Reading)
    (c : CaseFacts)
    (choice : Fact) : Disposition :=
  match eligibility reading c with
  | .no => .unavailable
  | .unknown => .pendingEligibility
  | .yes =>
      match choice with
      | .yes => .referred
      | .no => .notReferred
      | .unknown => .pendingChoice

theorem disposition_iff
    (reading : Reading) (c : CaseFacts) (choice : Fact) :
    (disposition reading c choice = .referred ↔
      eligibility reading c = .yes ∧ choice = .yes) ∧
    (disposition reading c choice = .notReferred ↔
      eligibility reading c = .yes ∧ choice = .no) ∧
    (disposition reading c choice = .pendingChoice ↔
      eligibility reading c = .yes ∧ choice = .unknown) ∧
    (disposition reading c choice = .unavailable ↔
      eligibility reading c = .no) ∧
    (disposition reading c choice = .pendingEligibility ↔
      eligibility reading c = .unknown) := by
  cases h : eligibility reading c <;>
    cases choice <;>
    simp [disposition, h]

theorem eligible_choice_independent
    (reading : Reading) (c : CaseFacts)
    (h : eligibility reading c = .yes) :
    disposition reading c .yes = .referred ∧
    disposition reading c .no = .notReferred ∧
    disposition reading c .unknown = .pendingChoice := by
  simp [disposition, h]

theorem no_causation_excludes
    (reading : Reading) (c : CaseFacts)
    (h : c.causedDispute = .no) :
    eligibility reading c = .no := by
  exact (reference_excluded_iff reading c).mpr
    (Or.inr (Or.inr (Or.inr h)))

theorem wrong_version_excludes
    (reading : Reading) (c : CaseFacts)
    (h : c.versionApplicable = .no) :
    eligibility reading c = .no := by
  exact (reference_excluded_iff reading c).mpr
    (Or.inr (Or.inl h))

/-! ## Parallel interpretive candidates

The alternatives are deliberately unverified candidates.
Their mathematical difference is not a finding of a legal
conflict, nor a claim that both are settled judicial doctrine.
-/

def interpretationBasis :
    CnLaw.Interpretation.AuthorityBasis :=
  {
    kind := .judicialInterpretation
    sourceTitle :=
      "SPC Interpretation on Property Service Disputes, Article 4"
    documentNumber := "法释〔2020〕17号"
    effectiveDate := some 20210101
    scopeNote :=
      "Revised Article 4; temporal applicability separately established."
  }

def interpretationCandidate
    (reading : Reading) :
    CnLaw.Interpretation.Candidate CaseFacts :=
  {
    id :=
      match reading with
      | .inclusive => "property-user-reference-inclusive"
      | .cumulative => "property-user-reference-cumulative"
    provisionId := "property_service_interp#art4"
    methods := [.literal, .systematic]
    basis := interpretationBasis
    status := .unverified
    applies := fun c => c.versionApplicable = .yes
    holds := fun c => eligibility reading c = .yes
  }

/-! ## Executable regression witnesses

Synthetic cases only. These are not representations of facts
from published judgments.
-/

/-- A tenant with established contractual and legal violations
of the same conduct, causing a property service dispute. -/
def baseCase : CaseFacts :=
  {
    role := .tenant
    versionApplicable := .yes
    contractViolation := .yes
    lawViolation := .yes
    regulationViolation := .no
    covenantViolation := .no
    causedDispute := .yes
  }

theorem s1_role_switches (reading : Reading) :
    eligibility reading baseCase = .yes ∧
    eligibility reading
      { baseCase with role := .borrower } = .yes ∧
    eligibility reading
      { baseCase with role := .otherUser } = .yes ∧
    eligibility reading
      { baseCase with role := .owner } = .no ∧
    eligibility reading
      { baseCase with role := .nonUser } = .no ∧
    eligibility reading
      { baseCase with role := .unknown } = .unknown := by
  cases reading <;> decide

/-- Each case differs from baseCase in one input only. -/
theorem s2_causation_and_version_switches
    (reading : Reading) :
    eligibility reading baseCase = .yes ∧
    eligibility reading
      { baseCase with causedDispute := .no } = .no ∧
    eligibility reading
      { baseCase with causedDispute := .unknown } = .unknown ∧
    eligibility reading
      { baseCase with versionApplicable := .no } = .no ∧
    eligibility reading
      { baseCase with versionApplicable := .unknown } =
        .unknown := by
  cases reading <;> decide

/-- Changing only the court's choice does not change eligibility. -/
theorem s2_discretion_switches (reading : Reading) :
    disposition reading baseCase .yes = .referred ∧
    disposition reading baseCase .no = .notReferred ∧
    disposition reading baseCase .unknown =
      .pendingChoice ∧
    disposition reading
      { baseCase with causedDispute := .no }
      .yes = .unavailable ∧
    disposition reading
      { baseCase with causedDispute := .unknown }
      .yes = .pendingEligibility := by
  cases reading <;> decide

/-- Contract-only conduct, obtained by changing one field. -/
def contractOnly : CaseFacts :=
  { baseCase with lawViolation := .no }

/-- Norm-only conduct, obtained by changing one field. -/
def normOnly : CaseFacts :=
  { baseCase with contractViolation := .no }

theorem s2_single_violation_switches :
    eligibility .inclusive contractOnly = .yes ∧
    eligibility .cumulative contractOnly = .no ∧
    eligibility .inclusive normOnly = .yes ∧
    eligibility .cumulative normOnly = .no ∧
    eligibility .inclusive
      { contractOnly with contractViolation := .no } =
        .no ∧
    eligibility .cumulative
      { contractOnly with contractViolation := .no } =
        .no := by
  decide

theorem s2_each_norm_source :
    eligibility .inclusive
      { normOnly with lawViolation := .no } = .no ∧
    eligibility .inclusive
      { contractOnly with contractViolation := .no,
                          regulationViolation := .yes } =
        .yes ∧
    eligibility .inclusive
      { contractOnly with contractViolation := .no,
                          covenantViolation := .yes } =
        .yes := by
  decide

theorem s2_missing_violation_evidence :
    eligibility .inclusive
      { contractOnly with contractViolation := .unknown } =
        .unknown ∧
    eligibility .inclusive
      { baseCase with contractViolation := .unknown } =
        .yes ∧
    eligibility .cumulative
      { baseCase with contractViolation := .unknown } =
        .unknown ∧
    eligibility .inclusive
      { baseCase with lawViolation := .unknown } =
        .yes ∧
    eligibility .cumulative
      { baseCase with lawViolation := .unknown } =
        .unknown := by
  decide

/-- A concrete disagreement in a common temporal scope.
It is not a finding of an authoritative legal contradiction. -/
theorem interpretation_disagrees :
    CnLaw.Interpretation.DisagreeOn
      (fun c : CaseFacts => c.versionApplicable = .yes)
      (interpretationCandidate .inclusive).holds
      (interpretationCandidate .cumulative).holds := by
  refine ⟨contractOnly, rfl, Or.inl ⟨rfl, ?_⟩⟩
  change ¬ eligibility .cumulative contractOnly = .yes
  decide

/-- Neither unverified reading is a confirmed current interpretation. -/
theorem candidates_not_current :
    (interpretationCandidate .inclusive).isCurrent = false ∧
    (interpretationCandidate .cumulative).isCurrent = false := by
  decide

end CnLaw.Semantics.PropertyUserReference
