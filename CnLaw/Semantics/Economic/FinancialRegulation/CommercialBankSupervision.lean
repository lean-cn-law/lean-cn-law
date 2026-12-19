import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LawSource

/-!
# 《中华人民共和国商业银行法》第七章、第八章：接管、终止与法律责任结构

本模块形式化第 64 至 72 条的接管与退出结构（信用危机触发、接管最长二年、
接管终止事由、解散审批、撤销清算、破产宣告与法院清算、终止原因），
以及第 74 至 83 条的行政责任幅度结构：违法所得五十万元以上按一倍至五倍罚款、
不足五十万元时五十万元至二百万元定额罚款（第 74、76、83 条），
二十万元至五十万元定额罚款（第 75、77 条），十万元至三十万元罚款（第 80 条），
以及停业整顿、吊销许可证与刑事责任的适用。第 73 条第 2 款与第 79 条
已由 `CommercialBankFines` 覆盖，本模块不重复建模。
所有事实认定（是否发生信用危机、违法所得数额、情节是否特别严重）
由主管机关或法院核定。
-/

namespace CnLaw.Semantics.CommercialBankSupervision

open CnLaw CnLaw.LawSource CnLaw.LegalModel

@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_03_008", "2015-10-01", ArticleId.ordinary 67, "0"⟩
  quotation := "接管期限届满，国务院银行业监督管理机构可以决定延期，但接管期限最长不得超过二年。"

@[legal_model] structure SupervisionJudgments where
  takeoverAllowed : Bool → Bool → Bool
  takeoverMaxYears : Nat
  takeoverWithin : Nat → Bool
  terminationGroundCount : Nat
  decisionItemCount : Nat
  debtPreserved : Bool
  managementTransferred : Bool
  dissolutionApprovalRequired : Bool
  liquidationOnRevocation : Bool
  bankruptcyRegulatorConsent : Bool
  terminationCauseCount : Nat
  staffDisciplineRequired : Bool
  stopBusinessAllowed : Bool
  licenseRevocationAllowed : Bool
  illegalGainThreshold : Nat
  penaltyMultiplier : Nat
  penaltyRange : Nat → Nat × Nat
  simpleFine : Nat × Nat
  reportingFine : Nat × Nat

@[legal_model] def moduleJudgments : SupervisionJudgments where
  takeoverAllowed := fun crisis severe => crisis && severe
  takeoverMaxYears := 2
  takeoverWithin := fun years => decide (years ≤ 2)
  terminationGroundCount := 2
  decisionItemCount := 4
  debtPreserved := true
  managementTransferred := true
  dissolutionApprovalRequired := true
  liquidationOnRevocation := true
  bankruptcyRegulatorConsent := true
  terminationCauseCount := 3
  staffDisciplineRequired := true
  stopBusinessAllowed := true
  licenseRevocationAllowed := true
  illegalGainThreshold := 500_000
  penaltyMultiplier := 5
  penaltyRange := fun gain => if gain < 500_000 then (500_000, 2_000_000) else (gain, 5 * gain)
  simpleFine := (200_000, 500_000)
  reportingFine := (100_000, 300_000)

@[legal_model] def statuteModel : LegalModel SupervisionJudgments :=
  ⟨{ source := statuteText, methods := [.literal, .systematic]
     conclusion := "接管期限届满可延期，但最长不得超过二年；违法所得五十万元以上按一倍至五倍罚款，不足五十万元处五十万元至二百万元罚款；直接责任人员应给予纪律处分。"
     scopeNote := "仅建模第 64 至 72 条与第 74 至 83 条的接管、终止与罚款幅度结构；第 73 条第 2 款与第 79 条由 CommercialBankFines 另行覆盖，本模块不重复。"
     externalFacts := ["是否已经或可能发生信用危机且严重影响存款人利益、违法所得的认定数额、情节是否特别严重或逾期不改正、个案裁量。"] },
   moduleJudgments⟩

/-! ## 第 64 条：接管触发 -/

theorem takeover_iff (crisis severe : Bool) :
    moduleJudgments.takeoverAllowed crisis severe = true ↔
      (crisis = true ∧ severe = true) := by
  cases crisis <;> cases severe <;> decide

theorem takeover_requires_both :
    moduleJudgments.takeoverAllowed true false = false ∧
    moduleJudgments.takeoverAllowed false true = false ∧
    moduleJudgments.takeoverAllowed true true = true := by
  decide

/-! ## 第 65 至 67 条：接管决定、实施与最长二年 -/

theorem takeover_decision_four_items : moduleJudgments.decisionItemCount = 4 := rfl
theorem takeover_debt_preserved : moduleJudgments.debtPreserved = true := rfl
theorem takeover_management_transferred : moduleJudgments.managementTransferred = true := rfl

theorem takeover_max_two_years : moduleJudgments.takeoverMaxYears = 2 := rfl

theorem takeover_within_iff (years : Nat) :
    moduleJudgments.takeoverWithin years = true ↔ years ≤ 2 := by
  simp [moduleJudgments]

theorem takeover_boundary_witnesses :
    moduleJudgments.takeoverWithin 2 = true ∧
    moduleJudgments.takeoverWithin 3 = false ∧
    moduleJudgments.takeoverWithin 1 = true := by
  decide

theorem takeover_within_monotone (a b : Nat) (h : a ≤ b)
    (hb : moduleJudgments.takeoverWithin b = true) :
    moduleJudgments.takeoverWithin a = true := by
  have h1 : b ≤ 2 := (takeover_within_iff b).1 hb
  exact (takeover_within_iff a).2 (Nat.le_trans h h1)

/-! ## 第 68 条：接管终止事由 -/

theorem two_termination_grounds : moduleJudgments.terminationGroundCount = 2 := rfl

/-! ## 第 69 至 72 条：解散、撤销、破产与终止 -/

theorem dissolution_approval_required : moduleJudgments.dissolutionApprovalRequired = true := rfl
theorem liquidation_on_revocation : moduleJudgments.liquidationOnRevocation = true := rfl
theorem bankruptcy_regulator_consent : moduleJudgments.bankruptcyRegulatorConsent = true := rfl
theorem three_termination_causes : moduleJudgments.terminationCauseCount = 3 := rfl

theorem exit_route_conjunction :
    moduleJudgments.dissolutionApprovalRequired = true ∧
    moduleJudgments.liquidationOnRevocation = true ∧
    moduleJudgments.bankruptcyRegulatorConsent = true := by
  decide

/-! ## 第 74 至 83 条：罚款幅度与行政责任 -/

theorem illegal_gain_threshold : moduleJudgments.illegalGainThreshold = 500_000 := rfl
theorem penalty_multiplier_value : moduleJudgments.penaltyMultiplier = 5 := rfl

theorem penalty_range_fixed (gain : Nat) (h : gain < 500_000) :
    moduleJudgments.penaltyRange gain = (500_000, 2_000_000) := by
  simp [moduleJudgments, h]

theorem penalty_range_multiple (gain : Nat) (h : 500_000 ≤ gain) :
    moduleJudgments.penaltyRange gain = (gain, 5 * gain) := by
  have hn : ¬ gain < 500_000 := Nat.not_lt.mpr h
  simp [moduleJudgments, hn]

theorem penalty_range_nonempty (gain : Nat) :
    (moduleJudgments.penaltyRange gain).1 ≤ (moduleJudgments.penaltyRange gain).2 := by
  unfold moduleJudgments
  dsimp only
  split <;> omega

theorem penalty_floor_monotone (a b : Nat) (h : a ≤ b) :
    (moduleJudgments.penaltyRange a).1 ≤ (moduleJudgments.penaltyRange b).1 := by
  unfold moduleJudgments
  dsimp only
  split <;> split <;> omega

theorem penalty_ceiling_monotone (a b : Nat) (h : a ≤ b) :
    (moduleJudgments.penaltyRange a).2 ≤ (moduleJudgments.penaltyRange b).2 := by
  unfold moduleJudgments
  dsimp only
  split <;> split <;> omega

theorem penalty_boundary_witnesses :
    moduleJudgments.penaltyRange 0 = (500_000, 2_000_000) ∧
    moduleJudgments.penaltyRange 499_999 = (500_000, 2_000_000) ∧
    moduleJudgments.penaltyRange 500_000 = (500_000, 2_500_000) ∧
    moduleJudgments.penaltyRange 500_001 = (500_001, 2_500_005) := by
  decide

theorem simple_fine_range : moduleJudgments.simpleFine = (200_000, 500_000) := rfl
theorem reporting_fine_range : moduleJudgments.reportingFine = (100_000, 300_000) := rfl

theorem simple_fine_nonempty :
    moduleJudgments.simpleFine.1 ≤ moduleJudgments.simpleFine.2 := by
  decide

theorem reporting_fine_nonempty :
    moduleJudgments.reportingFine.1 ≤ moduleJudgments.reportingFine.2 := by
  decide

theorem staff_discipline_required : moduleJudgments.staffDisciplineRequired = true := rfl
theorem stop_business_permitted : moduleJudgments.stopBusinessAllowed = true := rfl
theorem license_revocation_permitted : moduleJudgments.licenseRevocationAllowed = true := rfl

theorem administrative_remedies_conjunction :
    moduleJudgments.stopBusinessAllowed = true ∧
    moduleJudgments.licenseRevocationAllowed = true ∧
    moduleJudgments.staffDisciplineRequired = true := by
  decide

end CnLaw.Semantics.CommercialBankSupervision
