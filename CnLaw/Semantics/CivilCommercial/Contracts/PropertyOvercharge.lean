import Std
import CnLaw.Kernel.Interpretation

/-!
# PropertyOvercharge

Property service dispute interpretation, Article 2.
2020 revision, effective 2021-01-01.

Links to Civil Code Articles 278 and 944.
Cases calibrate the model but do not constitute its normative source.

Amounts are exact natural numbers in RMB fen.
Unknown evidence is distinct from established negative evidence.
-/

namespace CnLaw.Semantics.PropertyOvercharge

inductive Evidence where
  | no
  | unknown
  | yes
  deriving DecidableEq, Repr, Inhabited

def both : Evidence → Evidence → Evidence
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

def either : Evidence → Evidence → Evidence
  | .yes, _ => .yes
  | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown

def negate : Evidence → Evidence
  | .yes => .no
  | .no => .yes
  | .unknown => .unknown

theorem both_yes_iff (a b : Evidence) :
    both a b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

theorem either_yes_iff (a b : Evidence) :
    either a b = .yes ↔ a = .yes ∨ b = .yes := by
  cases a <;> cases b <;> decide

/--
The kind identifies the disputed charge component,
not the complete property service invoice.

Duplicate means charging again for the same legally
identified item and period, not merely two instalments.
-/
inductive ChargeKind where
  | scopeExpansion
  | rateIncrease
  | duplicate
  | ordinary
  | unknown
  deriving DecidableEq, Repr

/--
The strict interpretation requires collective approval
for a substantive fee adjustment.

The existing-term interpretation additionally distinguishes
implementation of an independently established, lawful
and already effective pricing mechanism from a new
substantive adjustment.

The second interpretation is a review candidate, not an
established exception to Article 278.
-/
inductive AdjustmentReading where
  | strict
  | existingTerm
  deriving DecidableEq, Repr

structure ChargeFacts where
  kind : ChargeKind := .unknown

  -- Violation of the contract or applicable mandatory
  -- law, regulation or departmental rule.
  contractBreach : Evidence := .unknown
  lawBreach : Evidence := .unknown
  regulationBreach : Evidence := .unknown
  departmentalRuleBreach : Evidence := .unknown

  -- Article 278 interface: lawful collective decision.
  -- No fabricated voting statistics.
  collectiveDecision : Evidence := .unknown

  -- Remaining applicable requirements for adjustment,
  -- including contractual and regulatory requirements.
  otherAdjustmentRequirements : Evidence := .unknown

  -- Independently established lawful implementation of
  -- an existing pricing term, not mere notice or payment.
  existingTermImplementation : Evidence := .unknown
  deriving Repr

def breach (f : ChargeFacts) : Evidence :=
  either f.contractBreach
    (either f.lawBreach
      (either f.regulationBreach f.departmentalRuleBreach))

def adjustmentAuthority
    (reading : AdjustmentReading)
    (f : ChargeFacts) : Evidence :=
  match reading with
  | .strict => f.collectiveDecision
  | .existingTerm =>
      either f.collectiveDecision f.existingTermImplementation

def validAdjustment
    (reading : AdjustmentReading)
    (f : ChargeFacts) : Evidence :=
  both (negate (breach f))
    (both (adjustmentAuthority reading f)
      f.otherAdjustmentRequirements)

/--
Article 2, paragraph 1: classification of the disputed
charge component.

For an actual rate adjustment, established lack of
required authority or other mandatory requirements
precludes effective adjustment.

An ordinary charge is outside this particular
overcharge classification, not necessarily lawful
under every other rule.
-/
def illegalCharge
    (reading : AdjustmentReading)
    (f : ChargeFacts) : Evidence :=
  match f.kind with
  | .scopeExpansion => breach f
  | .rateIncrease => negate (validAdjustment reading f)
  | .duplicate => breach f
  | .ordinary => .no
  | .unknown => .unknown

structure RemedyFacts where
  -- Outstanding disputed component demanded by provider.
  unpaidDemand : Evidence := .unknown

  -- Owner raises the illegal-charge defence.
  illegalChargeDefenseRaised : Evidence := .unknown

  -- Provider has actually collected the disputed amount.
  collected : Evidence := .unknown

  -- Owner requests return of the collected illegal charge.
  refundRequested : Evidence := .unknown

  -- Independently established illegal amount collected.
  -- Not total property fees or a reverse-engineered amount.
  collectedIllegalFen : Option Nat := none
  deriving Repr

def defenseSupport
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (r : RemedyFacts) : Evidence :=
  both (illegalCharge reading f)
    (both r.unpaidDemand r.illegalChargeDefenseRaised)

def refundSupport
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (r : RemedyFacts) : Evidence :=
  both (illegalCharge reading f)
    (both r.collected r.refundRequested)

/--
Quantification is separate from entitlement.
An established refund ground may coexist with an
unestablished amount.

Zero is not a positive collected illegal amount.
An inconsistent zero input does not establish a
quantified award.
-/
def refundFen
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (r : RemedyFacts) : Option Nat :=
  match refundSupport reading f r with
  | .yes =>
      match r.collectedIllegalFen with
      | some n => if 0 < n then some n else none
      | none => none
  | _ => none

/--
Article 944 interface for a distinct, lawful agreed
charge component.

This does not reimplement collection, reminder,
litigation or arbitration rules.
-/
structure OrdinaryFeeFacts where
  lawfulAgreedComponent : Evidence := .unknown
  conformingService : Evidence := .unknown
  onlyNonUseDefense : Evidence := .unknown
  deriving Repr

def nonUseDefenseExcluded
    (f : OrdinaryFeeFacts) : Evidence :=
  both f.lawfulAgreedComponent
    (both f.conformingService f.onlyNonUseDefense)

-- =========================================================
-- S1: Scope, increased rates, duplicate charging.
-- =========================================================

theorem breach_iff (f : ChargeFacts) :
    breach f = .yes ↔
      f.contractBreach = .yes ∨
      f.lawBreach = .yes ∨
      f.regulationBreach = .yes ∨
      f.departmentalRuleBreach = .yes := by
  simp only [breach, either_yes_iff]

theorem expansion_rule
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (h : f.kind = .scopeExpansion) :
    illegalCharge reading f = breach f := by
  simp [illegalCharge, h]

theorem duplicate_rule
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (h : f.kind = .duplicate) :
    illegalCharge reading f = breach f := by
  simp [illegalCharge, h]

theorem increase_rule
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (h : f.kind = .rateIncrease) :
    illegalCharge reading f =
      negate (validAdjustment reading f) := by
  simp [illegalCharge, h]

/--
Article 278: an established absence of required
collective approval defeats a substantive adjustment
under the strict reading.
-/
theorem strict_no_collective_decision
    (f : ChargeFacts)
    (hk : f.kind = .rateIncrease)
    (hv : f.collectiveDecision = .no) :
    illegalCharge .strict f = .yes := by
  rw [increase_rule .strict f hk]
  unfold validAdjustment adjustmentAuthority
  rw [hv]
  cases breach f <;>
    cases f.otherAdjustmentRequirements <;> rfl

theorem effective_adjustment_not_illegal
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (hk : f.kind = .rateIncrease)
    (hv : validAdjustment reading f = .yes) :
    illegalCharge reading f = .no := by
  rw [increase_rule reading f hk, hv]
  rfl

/--
《民法典》第278条与物业服务纠纷司法解释第2条：履行既有合法定价条款是否仍需重新共同决定？
仅讨论提高收费标准、无独立违约或违法事由、其余调价条件满足且未作新共同决定的情形。
若确认属于履行既有合法条款，严格口径与既有条款口径对是否构成擅自提价结论相反。
此为待复核的解释分歧，不是已确认的法律缺陷。
-/
theorem readings_diverge
    (f : ChargeFacts)
    (hk : f.kind = .rateIncrease)
    (hb : breach f = .no)
    (hv : f.collectiveDecision = .no)
    (ho : f.otherAdjustmentRequirements = .yes)
    (he : f.existingTermImplementation = .yes) :
    illegalCharge .strict f = .yes ∧
    illegalCharge .existingTerm f = .no := by
  constructor
  · exact strict_no_collective_decision f hk hv
  · apply effective_adjustment_not_illegal
      .existingTerm f hk
    simp [validAdjustment, adjustmentAuthority,
      hb, hv, ho, he, negate, either, both]

theorem missing_vote_remains_unknown
    (f : ChargeFacts)
    (hk : f.kind = .rateIncrease)
    (hb : breach f = .no)
    (hv : f.collectiveDecision = .unknown)
    (ho : f.otherAdjustmentRequirements = .yes) :
    illegalCharge .strict f = .unknown := by
  simp [illegalCharge, hk, validAdjustment,
    adjustmentAuthority, hb, hv, ho, negate, both]

-- =========================================================
-- S2: Unpaid defence and collected-charge restitution.
-- =========================================================

/--
Representative substantive theorem for Article 2.
The two remedies have distinct factual and procedural
conditions; neither follows from the other alone.
-/
theorem article2_remedies_iff
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (r : RemedyFacts) :
    (defenseSupport reading f r = .yes ↔
      illegalCharge reading f = .yes ∧
      r.unpaidDemand = .yes ∧
      r.illegalChargeDefenseRaised = .yes) ∧
    (refundSupport reading f r = .yes ↔
      illegalCharge reading f = .yes ∧
      r.collected = .yes ∧
      r.refundRequested = .yes) := by
  simp [defenseSupport, refundSupport, both_yes_iff]

theorem unpaid_only_no_refund
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (r : RemedyFacts)
    (h : r.collected = .no) :
    refundSupport reading f r = .no := by
  unfold refundSupport
  rw [h]
  cases illegalCharge reading f <;>
    cases r.refundRequested <;> rfl

theorem collection_unknown
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (r : RemedyFacts)
    (hi : illegalCharge reading f = .yes)
    (hc : r.collected = .unknown)
    (hr : r.refundRequested = .yes) :
    refundSupport reading f r = .unknown := by
  simp [refundSupport, hi, hc, hr, both]

theorem refund_exact_fen
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (r : RemedyFacts)
    (n : Nat)
    (hs : refundSupport reading f r = .yes)
    (ha : r.collectedIllegalFen = some n)
    (hp : 0 < n) :
    refundFen reading f r = some n := by
  simp [refundFen, hs, ha, hp]

theorem refund_amount_missing
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (r : RemedyFacts)
    (h : r.collectedIllegalFen = none) :
    refundFen reading f r = none := by
  unfold refundFen
  rw [h]
  cases refundSupport reading f r <;> rfl

theorem refund_zero_not_positive_award
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (r : RemedyFacts)
    (h : r.collectedIllegalFen = some 0) :
    refundFen reading f r = none := by
  unfold refundFen
  rw [h]
  cases refundSupport reading f r <;> decide

-- =========================================================
-- Cross-article consistency: Articles 278 and 944.
-- =========================================================

theorem art944_non_use_iff (f : OrdinaryFeeFacts) :
    nonUseDefenseExcluded f = .yes ↔
      f.lawfulAgreedComponent = .yes ∧
      f.conformingService = .yes ∧
      f.onlyNonUseDefense = .yes := by
  simp only [nonUseDefenseExcluded, both_yes_iff]

/--
The exclusion of a mere non-use defence for a lawful
component and the defence against a distinct illegal
component are compatible.

Article 944 is not a blanket validation of charges.
-/
theorem art944_compatible_with_article2
    (reading : AdjustmentReading)
    (f : ChargeFacts)
    (r : RemedyFacts)
    (ordinary : OrdinaryFeeFacts)
    (ho : nonUseDefenseExcluded ordinary = .yes)
    (hi : illegalCharge reading f = .yes)
    (hu : r.unpaidDemand = .yes)
    (hd : r.illegalChargeDefenseRaised = .yes) :
    nonUseDefenseExcluded ordinary = .yes ∧
    defenseSupport reading f r = .yes := by
  exact ⟨ho, by simp [defenseSupport, hi, hu, hd, both]⟩

-- =========================================================
-- Executable scenario fixtures.
-- All examples here are synthetic, not case findings.
-- =========================================================

def lawfulIncrease : ChargeFacts := {
  kind := .rateIncrease
  contractBreach := .no
  lawBreach := .no
  regulationBreach := .no
  departmentalRuleBreach := .no
  collectiveDecision := .yes
  otherAdjustmentRequirements := .yes
  existingTermImplementation := .no
}

def unauthorizedIncrease : ChargeFacts :=
  { lawfulIncrease with collectiveDecision := .no }

def expandedCharge : ChargeFacts :=
  { lawfulIncrease with
    kind := .scopeExpansion
    contractBreach := .yes }

def duplicateCharge : ChargeFacts :=
  { expandedCharge with kind := .duplicate }

def unpaidExample : RemedyFacts := {
  unpaidDemand := .yes
  illegalChargeDefenseRaised := .yes
  collected := .no
  refundRequested := .yes
}

def paidExample : RemedyFacts := {
  unpaidDemand := .no
  illegalChargeDefenseRaised := .yes
  collected := .yes
  refundRequested := .yes
  collectedIllegalFen := some 100
}

def ordinaryExample : OrdinaryFeeFacts := {
  lawfulAgreedComponent := .yes
  conformingService := .yes
  onlyNonUseDefense := .yes
}

-- S1: Three prohibited charging patterns.

example : illegalCharge .strict expandedCharge = .yes := by
  decide

example : illegalCharge .strict duplicateCharge = .yes := by
  decide

example :
    illegalCharge .strict unauthorizedIncrease = .yes := by
  decide

-- Single-variable counterexamples: breach established/no.

example :
    illegalCharge .strict
      { expandedCharge with contractBreach := .no } = .no := by
  decide

example :
    illegalCharge .strict
      { duplicateCharge with contractBreach := .no } = .no := by
  decide

-- Single-variable counterexample: collective approval.

example : illegalCharge .strict lawfulIncrease = .no := by
  decide

-- Collective approval alone does not cure other violations.

example :
    illegalCharge .strict
      { lawfulIncrease with regulationBreach := .yes } =
      .yes := by
  decide

-- A departmental-rule violation is independently sufficient.

example :
    illegalCharge .strict
      { expandedCharge with
        contractBreach := .no
        departmentalRuleBreach := .yes } = .yes := by
  decide

-- Missing evidence is not an established violation.

example :
    illegalCharge .strict
      { expandedCharge with contractBreach := .unknown } =
      .unknown := by
  decide

example :
    illegalCharge .strict
      { lawfulIncrease with collectiveDecision := .unknown } =
      .unknown := by
  decide

example :
    illegalCharge .strict
      { lawfulIncrease with kind := .unknown } = .unknown := by
  decide

-- Parallel interpretation: existing lawful pricing term.

example :
    illegalCharge .strict
      { unauthorizedIncrease with
        existingTermImplementation := .yes } = .yes ∧
    illegalCharge .existingTerm
      { unauthorizedIncrease with
        existingTermImplementation := .yes } = .no := by
  decide

-- Missing existing-term evidence does not establish validity.

example :
    illegalCharge .existingTerm
      { unauthorizedIncrease with
        existingTermImplementation := .unknown } =
      .unknown := by
  decide

-- S2: Unpaid versus paid.

example :
    defenseSupport .strict unauthorizedIncrease unpaidExample =
      .yes := by
  decide

example :
    refundSupport .strict unauthorizedIncrease unpaidExample =
      .no := by
  decide

example :
    defenseSupport .strict unauthorizedIncrease paidExample =
      .no := by
  decide

example :
    refundSupport .strict unauthorizedIncrease paidExample =
      .yes := by
  decide

example :
    refundFen .strict unauthorizedIncrease paidExample =
      some 100 := by
  decide

-- Single-variable change: whether refund was requested.

example :
    refundSupport .strict unauthorizedIncrease
      { paidExample with refundRequested := .no } = .no := by
  decide

-- Missing collection evidence.

example :
    refundSupport .strict unauthorizedIncrease
      { paidExample with collected := .unknown } =
      .unknown := by
  decide

-- Established entitlement, amount not established.

example :
    refundSupport .strict unauthorizedIncrease
      { paidExample with collectedIllegalFen := none } = .yes ∧
    refundFen .strict unauthorizedIncrease
      { paidExample with collectedIllegalFen := none } = none := by
  decide

-- Exact fen boundaries.

example :
    refundFen .strict unauthorizedIncrease
      { paidExample with collectedIllegalFen := some 0 } =
      none := by
  decide

example :
    refundFen .strict unauthorizedIncrease
      { paidExample with collectedIllegalFen := some 1 } =
      some 1 := by
  decide

-- Payment alone does not establish unlawful charging.

example :
    refundSupport .strict lawfulIncrease paidExample =
      .no := by
  decide

-- Mixed invoice: lawful base fee plus unlawful component.

example :
    nonUseDefenseExcluded ordinaryExample = .yes ∧
    defenseSupport .strict unauthorizedIncrease unpaidExample =
      .yes := by
  decide

example :
    nonUseDefenseExcluded
      { ordinaryExample with conformingService := .unknown } =
      .unknown := by
  decide

open CnLaw.Interpretation

/-- Only the classification of an apparent increase under an existing term
is compared. Neither candidate establishes that such a term is valid. -/
def rateCandidate (mode : AdjustmentReading) : Candidate ChargeFacts where
  id := match mode with
    | .strict => "property-rate-strict"
    | .existingTerm => "property-rate-existing-term"
  provisionId := "property_service_interp:2"
  methods := [.literal]
  basis := {
    kind := .counterfactualOrDraft
    sourceTitle := "Art. 2 and Civil Code Art. 278: adjustment or execution of a pricing term"
    scopeNote := "Competing readings for review only."
  }
  status := .unverified
  applies := fun f => f.kind = .rateIncrease
  holds := fun f => illegalCharge mode f = .yes

theorem rate_disagreement :
    DisagreeOn (fun f => f.kind = .rateIncrease)
      (rateCandidate .strict).holds (rateCandidate .existingTerm).holds := by
  let f := { unauthorizedIncrease with existingTermImplementation := .yes }
  have h := readings_diverge f rfl rfl rfl rfl rfl
  refine ⟨f, rfl, Or.inl ⟨h.1, ?_⟩⟩
  change ¬ illegalCharge .existingTerm f = .yes
  simp [h.2]

theorem rate_candidates_unverified (mode : AdjustmentReading) :
    (rateCandidate mode).isCurrent = false := by rfl

end CnLaw.Semantics.PropertyOvercharge
