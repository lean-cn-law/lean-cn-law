import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LawSource

/-!
# 《中华人民共和国商业银行法》第七章、第八章：接管（非重叠部分）与行政责任

本模块只保留主干第一批模块未深度覆盖的条文与款、项，形式化第 65、67、68、74、75、76、
77、78、80、81 条：

- 第 65 条：接管决定应载明四项内容；
- 第 67 条：接管延期由国务院银行业监督管理机构决定，最长不得超过二年；
- 第 68 条：接管终止的法定情形共三项（期限或延期届满；届满前恢复正常经营能力；
  届满前被合并或依法宣告破产）；
- 第 74、75 条：国务院银行业监督管理机构直接责令改正并处罚款；第 76、77 条：中国人民银行
  责令改正并处罚款，情节特别严重或者逾期不改正的只能建议国务院银行业监督管理机构责令停业
  整顿或者吊销经营许可证；四类罚款幅度以“分”为单位精确刻画；
- 第 78 条：对第 73 至 77 条情形直接负责的董事、高管和其他直接责任人员给予纪律处分，
  构成犯罪的追究刑事责任；
- 第 80 条：未按规定向银监会或人民银行报送文件资料，须逾期不改正才处十万元以上三十万元
  以下罚款（两家机关分别管辖）；
- 第 81 条：擅自设立商业银行、非法吸收或变相吸收公众存款、伪造变造转让经营许可证的
  刑事责任与取缔。

范围划分（不重复登记）：
- 第 64、66、69 至 72 条由主干 `TakeoverAndExit` 深度核验，本模块不再建模、不再登记。
- 第 73 条第 2 款、第 79 条由 `CommercialBankFines` 核验；第 82、83 条由主干 `Liability`
  核验，本模块均不重复。
- 所有金额字段单位均为“分”（五十万元 = 50,000,000 分；二百万元 = 200,000,000 分；
  二十万元 = 20,000,000 分；十万元 = 10,000,000 分；三十万元 = 30,000,000 分）。
-/

namespace CnLaw.Semantics.CommercialBankSupervision

open CnLaw CnLaw.LawSource CnLaw.LegalModel

@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_03_008", "2015-10-01", ArticleId.ordinary 67, "0"⟩
  quotation := "接管期限届满，国务院银行业监督管理机构可以决定延期，但接管期限最长不得超过二年。"

@[legal_model] structure SupervisionJudgments where
  -- 第 65 条
  decisionItemCount : Nat
  -- 第 67 条
  takeoverMaxYears : Nat
  takeoverWithin : Nat → Bool
  -- 第 68 条
  terminationGroundCount : Nat
  -- 第 74、76 条（违法所得五十万元以上倍数罚款，不足或无违法所得固定罚款）
  illegalGainThreshold : Nat
  penaltyMultiplier : Nat
  penaltyRange : Nat → Nat × Nat
  -- 第 75、77 条固定罚款幅度
  simpleFine : Nat × Nat
  -- 第 80 条报送逾期不改罚款幅度
  reportingFine : Nat × Nat
  illegalGainsConfiscated : Bool
  cbircDirectPenalties : Bool
  pbocDirectPenalties : Bool
  cbircMayOrderSuspensionOrRevocation : Bool
  pbocMayOnlyRecommendSuspensionOrRevocation : Bool
  seriousOrOverdueRequired : Bool
  criminalLiabilityIfCrime : Bool
  overdueNotCorrectedRequired : Bool
  cbircReportingPenalty : Bool
  pbocReportingPenalty : Bool
  reportingFineApplies : Bool → Nat → Bool
  -- 第 78 条
  staffDisciplineRequired : Bool
  -- 第 81 条
  unlicensedEstablishmentLiabilityIfCrime : Bool
  unlawfulDepositTakingLiabilityIfCrime : Bool
  cbircBansIllegalEntity : Bool
  licenseForgeryCriminalIfCrime : Bool

@[legal_model] def moduleJudgments : SupervisionJudgments where
  decisionItemCount := 4
  takeoverMaxYears := 2
  takeoverWithin := fun years => decide (years ≤ 2)
  terminationGroundCount := 3
  illegalGainThreshold := 50_000_000
  penaltyMultiplier := 5
  penaltyRange := fun gain =>
    if gain < 50_000_000 then (50_000_000, 200_000_000) else (gain, 5 * gain)
  simpleFine := (20_000_000, 50_000_000)
  reportingFine := (10_000_000, 30_000_000)
  illegalGainsConfiscated := true
  cbircDirectPenalties := true
  pbocDirectPenalties := true
  cbircMayOrderSuspensionOrRevocation := true
  pbocMayOnlyRecommendSuspensionOrRevocation := true
  seriousOrOverdueRequired := true
  criminalLiabilityIfCrime := true
  overdueNotCorrectedRequired := true
  cbircReportingPenalty := true
  pbocReportingPenalty := true
  reportingFineApplies := fun overdue amount =>
    overdue && decide (10_000_000 ≤ amount ∧ amount ≤ 30_000_000)
  staffDisciplineRequired := true
  unlicensedEstablishmentLiabilityIfCrime := true
  unlawfulDepositTakingLiabilityIfCrime := true
  cbircBansIllegalEntity := true
  licenseForgeryCriminalIfCrime := true

@[legal_model] def statuteModel : LegalModel SupervisionJudgments :=
  ⟨{ source := statuteText, methods := [.literal, .systematic]
     conclusion := "接管决定载明四项内容；接管延期由国务院银行业监督管理机构决定且最长不超过二年；接管终止有法定三项情形；银监会直接责令改正并处罚款，人民银行责令改正并处罚款、对停业整顿或吊销许可证仅可建议银监会；违法所得五十万元以上按一倍至五倍罚款，不足或无违法所得处五十万元至二百万元；第 75、77 条处二十万元至五十万元；第 80 条逾期不改正处十万元至三十万元；第 78 条及第 81 条分别规定纪律处分与刑事责任。"
     scopeNote := "仅建模第 65、67、68、74、75、76、77、78、80、81 条：接管决定、期限与终止三项事由；银监会与人民银行处罚权限分列、人民银行停业整顿/吊销仅建议；罚款幅度以分为单位精确刻画；第 80 条以逾期不改正为罚款前提；第 81 条刑事与取缔路径。第 64、66、69 至 72、82、83 条与第 73 条第 2 款、第 79 条由既有模块覆盖，本模块不重复。"
     externalFacts := ["是否发生信用危机、违法所得数额、情节是否特别严重、是否逾期不改正、是否构成犯罪、个案裁量及实际处罚金额。"] },
   moduleJudgments⟩

/-! ## 第 65 条：接管决定载明四项内容 -/

theorem takeover_decision_four_items : moduleJudgments.decisionItemCount = 4 := rfl

/-! ## 第 67 条：接管延期与最长二年 -/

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

/-! ## 第 68 条：接管终止法定情形共三项 -/

/-- 第 68 条明列（一）（二）（三）三项接管终止情形，计数为 3。 -/
theorem three_termination_grounds : moduleJudgments.terminationGroundCount = 3 := rfl

theorem termination_grounds_positive : 0 < moduleJudgments.terminationGroundCount := by decide

/-! ## 第 74 至 77 条：处罚权限分列与罚款幅度（单位：分） -/

theorem illegal_gain_threshold : moduleJudgments.illegalGainThreshold = 50_000_000 := rfl
theorem penalty_multiplier_value : moduleJudgments.penaltyMultiplier = 5 := rfl

theorem penalty_range_fixed (gain : Nat) (h : gain < 50_000_000) :
    moduleJudgments.penaltyRange gain = (50_000_000, 200_000_000) := by
  simp [moduleJudgments, h]

theorem penalty_range_multiple (gain : Nat) (h : 50_000_000 ≤ gain) :
    moduleJudgments.penaltyRange gain = (gain, 5 * gain) := by
  have hn : ¬ gain < 50_000_000 := Nat.not_lt.mpr h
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
    moduleJudgments.penaltyRange 0 = (50_000_000, 200_000_000) ∧
    moduleJudgments.penaltyRange 49_999_999 = (50_000_000, 200_000_000) ∧
    moduleJudgments.penaltyRange 50_000_000 = (50_000_000, 250_000_000) ∧
    moduleJudgments.penaltyRange 50_000_001 = (50_000_001, 250_000_005) := by
  decide

theorem simple_fine_range : moduleJudgments.simpleFine = (20_000_000, 50_000_000) := rfl
theorem reporting_fine_range : moduleJudgments.reportingFine = (10_000_000, 30_000_000) := rfl

theorem simple_fine_nonempty :
    moduleJudgments.simpleFine.1 ≤ moduleJudgments.simpleFine.2 := by
  decide

theorem reporting_fine_nonempty :
    moduleJudgments.reportingFine.1 ≤ moduleJudgments.reportingFine.2 := by
  decide

theorem illegal_gains_confiscated_required : moduleJudgments.illegalGainsConfiscated = true := rfl

/-- 权限分列：银监会可直接处罚并可责令停业整顿或吊销许可证；人民银行可直接处罚，
但停业整顿或吊销许可证仅可建议银监会；两者均以情节特别严重或逾期不改正为前提。 -/
theorem article74_77_authority_allocation :
    moduleJudgments.cbircDirectPenalties = true ∧
    moduleJudgments.pbocDirectPenalties = true ∧
    moduleJudgments.cbircMayOrderSuspensionOrRevocation = true ∧
    moduleJudgments.pbocMayOnlyRecommendSuspensionOrRevocation = true ∧
    moduleJudgments.seriousOrOverdueRequired = true ∧
    moduleJudgments.criminalLiabilityIfCrime = true := by
  decide

/-! ## 第 78 条：直接责任人员纪律处分与刑事责任 -/

theorem staff_discipline_required : moduleJudgments.staffDisciplineRequired = true := rfl

/-! ## 第 80 条：逾期不改正才处罚款，且银监会与人民银行分别管辖 -/

theorem article80_reporting_penalties :
    moduleJudgments.overdueNotCorrectedRequired = true ∧
    moduleJudgments.cbircReportingPenalty = true ∧
    moduleJudgments.pbocReportingPenalty = true := by
  decide

theorem reporting_fine_requires_overdue (amount : Nat) :
    moduleJudgments.reportingFineApplies false amount = false := by
  simp [moduleJudgments]

theorem reporting_fine_applies_iff (overdue : Bool) (amount : Nat) :
    moduleJudgments.reportingFineApplies overdue amount = true ↔
      overdue = true ∧ 10_000_000 ≤ amount ∧ amount ≤ 30_000_000 := by
  cases overdue <;> simp [moduleJudgments]

theorem reporting_fine_applies_witnesses :
    moduleJudgments.reportingFineApplies true 10_000_000 = true ∧
    moduleJudgments.reportingFineApplies true 30_000_000 = true ∧
    moduleJudgments.reportingFineApplies true 9_999_999 = false ∧
    moduleJudgments.reportingFineApplies true 30_000_001 = false ∧
    moduleJudgments.reportingFineApplies false 15_000_000 = false := by
  decide

/-! ## 第 81 条：擅自设立、非法吸收公众存款与许可证犯罪的刑事责任 -/

theorem article81_liability_routes :
    moduleJudgments.unlicensedEstablishmentLiabilityIfCrime = true ∧
    moduleJudgments.unlawfulDepositTakingLiabilityIfCrime = true ∧
    moduleJudgments.cbircBansIllegalEntity = true ∧
    moduleJudgments.licenseForgeryCriminalIfCrime = true := by
  decide

end CnLaw.Semantics.CommercialBankSupervision
