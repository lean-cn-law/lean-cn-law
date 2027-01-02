import CnLaw.Semantics.CivilCommercial.Company.LlcGovernance
import CnLaw.Semantics.CivilCommercial.Company.LlcEquityTransfer
import CnLaw.Semantics.CivilCommercial.Company.DirectorsOfficersDuties
import CnLaw.Semantics.CivilCommercial.Company.LegalLiabilityAndSupplementary

/-!
公司法（2023 年修订，2024 年 7 月 1 日施行）第 265 条第 2 项复核，线索 44da87991ded。
有限责任公司中出资恰半，表决权、重大影响和实际支配分别取证。
复用上游的两种待核读法，比较第 89 条第 3 款和第 192 条。每组输入针对同一主体与行为。
-/

namespace CnLaw.Findings.CompanyHalfControl

open CnLaw CnLaw.Organization
open CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance.LlcGovernance
open CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance.LlcEquityTransfer
open CnLaw.Semantics.CivilCommercial.CompanyLawPart2.DirectorsOfficersDuties
open CnLaw.Semantics.CivilCommercial.CompanyLawPart2.LegalLiabilityAndSupplementary

/-- 第 66 条第 2 款。普通决议，章程程序已遵守，分母为全体表决权。 -/
def ordinary (total yes : Nat) : FactStatus :=
  (art66LlcResolutionThresholds.expected ⟨total, yes, .negated, .established⟩).resolutionAdopted

theorem ordinary_iff (total yes : Nat) :
    ordinary total yes = .established ↔ yes ≤ total ∧ total < 2 * yes := by
  simpa only [ordinary, reduceCtorEq, false_and, false_or, true_and] using
    (art66_resolution_thresholds_iff ⟨total, yes, .negated, .established⟩).2.2.2.2.1

/-- 两名股东各有一半表决权，任一人单独赞成都不够，合计则达到门槛。 -/
theorem tied_votes (k : Nat) (hk : 0 < k) :
    ordinary (2 * k) k = .negated ∧ ordinary (2 * k) (2 * k) = .established := by
  rw [ordinary_iff]
  refine ⟨?_, by omega⟩
  apply (art66_resolution_thresholds_iff ⟨2 * k, k, .negated, .established⟩).2.2.2.2.2.mpr
  simp

/-- 第 65 条允许章程另作规定。比较按出资各半与另按有效章程分配 60 票的情形。 -/
theorem charter_vote_comparison :
    art65LlcVotingWeight.expected ⟨.negated, .undetermined, .established⟩ = .established ∧
    ordinary 100 50 = .negated ∧
    art65LlcVotingWeight.expected ⟨.established, .established, .negated⟩ = .established ∧
    ordinary 100 60 = .established := by
  decide +kernel

def atHalf (f : Art265ControllingShareholderFacts) : Prop :=
  0 < f.totalCapitalOrShares ∧ 2 * f.holderCapitalOrShares = f.totalCapitalOrShares

/-- 原证明比较“能否认定”。这里保留待核状态，两个分支都按原模型计算。 -/
theorem at_half_status (f : Art265ControllingShareholderFacts) (h : atHalf f) :
    art265IsControllingShareholder .literalStrictText f = .negated ∧
    art265IsControllingShareholder .systematicAtMostFifty f =
      f.votingRightsSufficientForMajorInfluence := by
  obtain ⟨hp, he⟩ := h
  have hb : f.holderCapitalOrShares ≤ f.totalCapitalOrShares := by omega
  simp only [art265IsControllingShareholder, hp, hb, and_self, he, Nat.lt_irrefl,
    Nat.le_refl, decide_true, decide_false, FactStatus.ofBool]
  cases f.votingRightsSufficientForMajorInfluence <;> exact ⟨rfl, rfl⟩

theorem away_from_half (f : Art265ControllingShareholderFacts) (h : ¬ atHalf f) :
    art265IsControllingShareholder .literalStrictText f =
      art265IsControllingShareholder .systematicAtMostFifty f := by
  by_cases hp : 0 < f.totalCapitalOrShares
  · have he : 2 * f.holderCapitalOrShares ≠ f.totalCapitalOrShares := fun he => h ⟨hp, he⟩
    have eq : (2 * f.holderCapitalOrShares < f.totalCapitalOrShares) ↔
        (2 * f.holderCapitalOrShares ≤ f.totalCapitalOrShares) := by omega
    simp only [art265IsControllingShareholder, eq]
  · simp [art265IsControllingShareholder, hp, FactStatus.ofBool, FactStatus.and]

/-- 第 89 条第 3 款。请求人是其他股东，权利滥用与由此造成的严重损害分别取证。 -/
structure Abuse where
  otherShareholder : FactStatus
  abusedRights : FactStatus
  severeHarmCaused : FactStatus

def Abuse.conditions (e : Abuse) : FactStatus :=
  (e.otherShareholder.and e.abusedRights).and e.severeHarmCaused

/-- 只替换第 3 款的合并事实，保留第 1 款的投票及决议事由。 -/
def buyout (r : Art265ControllingShareholderReading) (f : Art265ControllingShareholderFacts)
    (e : Abuse) (d : Art89Facts) : Art89Outcome :=
  art89DissentingShareholderBuyout.expected
    {d with controllingShareholderAbuseSevereHarm :=
      (art265IsControllingShareholder r f).and e.conditions}

theorem dissent_unchanged (r : Art265ControllingShareholderReading)
    (f : Art265ControllingShareholderFacts) (e : Abuse) (d : Art89Facts) :
    (buyout r f e d).dissentBuyoutRightTriggered =
      (art89DissentingShareholderBuyout.expected d).dissentBuyoutRightTriggered := by
  rfl

theorem buyout_iff (r : Art265ControllingShareholderReading)
    (f : Art265ControllingShareholderFacts) (e : Abuse) (d : Art89Facts) :
    (buyout r f e d).oppressionBuyoutRightTriggered = .established ↔
      art265IsControllingShareholder r f = .established ∧
      e.otherShareholder = .established ∧ e.abusedRights = .established ∧
      e.severeHarmCaused = .established := by
  change (art265IsControllingShareholder r f).and e.conditions = .established ↔ _
  simp only [Abuse.conditions, FactStatus.and_eq_established_iff, and_assoc]

/-- 严格读法与包含本数读法，在哪些情形下会改变第 3 款的三态结果。 -/
theorem buyout_difference_iff (f : Art265ControllingShareholderFacts) (e : Abuse) (d : Art89Facts) :
    (buyout .literalStrictText f e d).oppressionBuyoutRightTriggered ≠
      (buyout .systematicAtMostFifty f e d).oppressionBuyoutRightTriggered ↔
      atHalf f ∧ f.votingRightsSufficientForMajorInfluence ≠ .negated ∧ e.conditions ≠ .negated := by
  change (art265IsControllingShareholder .literalStrictText f).and e.conditions ≠
    (art265IsControllingShareholder .systematicAtMostFifty f).and e.conditions ↔ _
  by_cases h : atHalf f
  · rw [(at_half_status f h).1, (at_half_status f h).2]
    simp only [h, true_and]
    cases f.votingRightsSufficientForMajorInfluence <;> cases e.conditions <;> decide
  · simp [h, away_from_half f h]

/-- 第 3 款从未确认变成确认，比结果从否定变成待核需要更多证据。 -/
theorem buyout_gain_iff (f : Art265ControllingShareholderFacts) (e : Abuse) (d : Art89Facts) :
    ((buyout .literalStrictText f e d).oppressionBuyoutRightTriggered ≠ .established ∧
      (buyout .systematicAtMostFifty f e d).oppressionBuyoutRightTriggered = .established) ↔
      atHalf f ∧ f.votingRightsSufficientForMajorInfluence = .established ∧
      e.otherShareholder = .established ∧ e.abusedRights = .established ∧
      e.severeHarmCaused = .established := by
  by_cases h : atHalf f
  · simp [h, buyout_iff, (at_half_status f h).1, (at_half_status f h).2]
  · simp [h, buyout_iff, away_from_half f h]

/-- 第 192 条的独立事实。实际控制人身份取自第 265 条第 3 项。 -/
structure Instruction where
  otherDefinitions : Art265OtherDefinitionsFacts
  instructedDirectorOrOfficer : FactStatus
  harmfulActAsInstructed : FactStatus

def Instruction.actual (e : Instruction) : FactStatus :=
  (art265EvaluateOthers e.otherDefinitions).isActualController

def joint (r : Art265ControllingShareholderReading) (f : Art265ControllingShareholderFacts)
    (e : Instruction) : FactStatus :=
  art192JointLiability
    ⟨(art265IsControllingShareholder r f).or e.actual, e.instructedDirectorOrOfficer,
      e.harmfulActAsInstructed⟩

theorem joint_iff (r : Art265ControllingShareholderReading)
    (f : Art265ControllingShareholderFacts) (e : Instruction) :
    joint r f e = .established ↔
      (art265IsControllingShareholder r f = .established ∨
        e.otherDefinitions.canActuallyDominateViaInvestmentAgreementOrOther = .established) ∧
      e.instructedDirectorOrOfficer = .established ∧ e.harmfulActAsInstructed = .established := by
  unfold joint
  rw [(art192_shadow_instruction_iff _).1, FactStatus.or_eq_established_iff]
  rfl

/-- 已能证实实际支配时，控股股东读法不再影响该项责任，指示与损害仍须查明。 -/
theorem actual_controller (f : Art265ControllingShareholderFacts) (e : Instruction)
    (h : e.actual = .established) (r : Art265ControllingShareholderReading) :
    joint r f e = e.instructedDirectorOrOfficer.and e.harmfulActAsInstructed := by
  unfold joint
  rw [h]
  cases art265IsControllingShareholder r f <;>
    cases e.instructedDirectorOrOfficer <;> cases e.harmfulActAsInstructed <;> rfl

/-- 两种读法何时使第 192 条由未确认变为确认，包括实际支配尚待核实的情形。 -/
theorem joint_gain_iff (f : Art265ControllingShareholderFacts) (e : Instruction) :
    (joint .literalStrictText f e ≠ .established ∧
      joint .systematicAtMostFifty f e = .established) ↔
      atHalf f ∧ f.votingRightsSufficientForMajorInfluence = .established ∧
      e.actual ≠ .established ∧ e.instructedDirectorOrOfficer = .established ∧
      e.harmfulActAsInstructed = .established := by
  by_cases h : atHalf f
  · simp only [ne_eq, joint_iff, (at_half_status f h).1, (at_half_status f h).2,
      Instruction.actual, art265EvaluateOthers, h, true_and, reduceCtorEq, false_or]
    constructor
    · rintro ⟨hn, hi | ha, hi', hh⟩
      · exact ⟨hi, fun ha => hn ⟨ha, hi', hh⟩, hi', hh⟩
      · exact (hn ⟨ha, hi', hh⟩).elim
    · rintro ⟨hi, ha, hi', hh⟩
      exact ⟨fun h' => ha h'.1, Or.inl hi, hi', hh⟩
  · simp [h, joint, away_from_half f h]

/-- 实际支配已排除时，重大影响待核也可使结果从否定转为待核。
实际支配待核时，只有其余要件均已确认才能使结果发生变化。 -/
theorem joint_difference_iff (f : Art265ControllingShareholderFacts) (e : Instruction) :
    joint .literalStrictText f e ≠ joint .systematicAtMostFifty f e ↔
      atHalf f ∧
      ((e.actual = .negated ∧ f.votingRightsSufficientForMajorInfluence ≠ .negated ∧
          e.instructedDirectorOrOfficer ≠ .negated ∧ e.harmfulActAsInstructed ≠ .negated) ∨
       (e.actual = .undetermined ∧ f.votingRightsSufficientForMajorInfluence = .established ∧
          e.instructedDirectorOrOfficer = .established ∧ e.harmfulActAsInstructed = .established)) := by
  by_cases h : atHalf f
  · simp only [joint, h, true_and, (at_half_status f h).1, (at_half_status f h).2]
    cases e.actual <;> cases f.votingRightsSufficientForMajorInfluence <;>
      cases e.instructedDirectorOrOfficer <;> cases e.harmfulActAsInstructed <;> decide
  · simp [h, joint, away_from_half f h]

/-- 设指示事实、受指示行为及损害均已证实，单独改变实际支配的证据。 -/
def exampleInstruction (actual : FactStatus) : Instruction :=
  ⟨⟨.undetermined, actual, .undetermined, .undetermined⟩, .established, .established⟩

theorem buyout_only_changes (d : Art89Facts) :
    let f : Art265ControllingShareholderFacts := ⟨100, 50, .established⟩
    let e : Abuse := ⟨.established, .established, .established⟩
    (buyout .literalStrictText f e d).oppressionBuyoutRightTriggered = .negated ∧
    (buyout .systematicAtMostFifty f e d).oppressionBuyoutRightTriggered = .established ∧
    joint .literalStrictText f (exampleInstruction .established) = .established ∧
    joint .systematicAtMostFifty f (exampleInstruction .established) = .established := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem pending_influence (d : Art89Facts) :
    let f : Art265ControllingShareholderFacts := ⟨100, 50, .undetermined⟩
    let e : Abuse := ⟨.established, .established, .established⟩
    (buyout .systematicAtMostFifty f e d).oppressionBuyoutRightTriggered = .undetermined ∧
    joint .literalStrictText f (exampleInstruction .negated) = .negated ∧
    joint .systematicAtMostFifty f (exampleInstruction .negated) = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

theorem pending_actual_controller :
    let f : Art265ControllingShareholderFacts := ⟨100, 50, .established⟩
    joint .literalStrictText f (exampleInstruction .undetermined) = .undetermined ∧
    joint .systematicAtMostFifty f (exampleInstruction .undetermined) = .established ∧
    joint .systematicAtMostFifty f { exampleInstruction .established with
      instructedDirectorOrOfficer := .negated } = .negated := by
  decide +kernel

theorem both_pending_review (r : Art265ControllingShareholderReading)
    (f : Art265ControllingShareholderFacts) (day : Nat) :
    ¬ (art265ControllingCandidate r).eligibleAt day f := by
  intro h
  exact Bool.false_ne_true h.1

end CnLaw.Findings.CompanyHalfControl
