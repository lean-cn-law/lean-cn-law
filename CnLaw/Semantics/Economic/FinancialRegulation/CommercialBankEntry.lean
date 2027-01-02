import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LawSource
import CnLaw.Semantics.Economic.FinancialRegulation.BranchLicensing

/-!
# 《中华人民共和国商业银行法》第 24 条第 1 款第(5)项、第 28 条：股份变更与购买审批门槛

本模块只核验第 24 条第 1 款第(5)项“变更持有资本总额或者股份总额百分之五以上的股东”
与第 28 条“购买商业银行股份总额百分之五以上”的事先审批门槛，采用 `Option Bool`
三态返回：分母（资本总额或股份总额）为正时按精确比例 `5 * total ≤ 100 * shares`
返回 `some true` / `some false`；分母为零时不能形成比例，返回 `none`（未定），
不判为达标。

主干 `BranchLicensing` 已核验第 24 条第 1 款第(3)项迁址审批，本模块显式 `import`
该模块并在覆盖分片登记差异增量：本模块新增第 24 条第 1 款第(5)项及第 28 条的比例门槛
与零分母防护。第 11 至 16、19、23 条已由主干 `Establishment`、`BranchLicensing`
模块深度核验，本模块不再重复登记。
-/

namespace CnLaw.Semantics.CommercialBankEntry

open CnLaw CnLaw.LawSource CnLaw.LegalModel

@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_03_008", "2015-10-01", ArticleId.ordinary 28, "0"⟩
  quotation := "任何单位和个人购买商业银行股份总额百分之五以上的，应当事先经国务院银行业监督管理机构批准。"

@[legal_source] def article24ChangeSource : SourceText where
  provision := ⟨.registered "cn_03_008", "2015-10-01", ArticleId.ordinary 24, "1.5"⟩
  quotation := "（五）变更持有资本总额或者股份总额百分之五以上的股东；"

@[legal_model] structure EntryJudgments where
  shareholdingPercent : Nat
  shareChangePercent : Nat
  /-- 第 28 条：购买股份总额百分之五以上。`shares` 为购买的股份额，`total` 为股份总额。 -/
  shareholdingTrigger : Nat → Nat → Option Bool
  /-- 第 24 条第 1 款第(5)项：变更持有资本总额或股份总额百分之五以上股东。 -/
  changeTrigger : Nat → Nat → Option Bool

@[legal_model] def moduleJudgments : EntryJudgments where
  shareholdingPercent := 5
  shareChangePercent := 5
  shareholdingTrigger := fun shares total =>
    if total = 0 then none
    else some (decide (5 * total ≤ 100 * shares))
  changeTrigger := fun shares total =>
    if total = 0 then none
    else some (decide (5 * total ≤ 100 * shares))

@[legal_model] def statuteModel : LegalModel EntryJudgments :=
  ⟨{ source := statuteText, methods := [.literal, .systematic]
     conclusion := "购买商业银行股份总额百分之五以上，以及变更持有资本总额或者股份总额百分之五以上的股东，须事先经国务院银行业监督管理机构批准；分母（股份总额或资本总额）须为正，零分母返回未定，不判为达标。"
     scopeNote := "仅建模第 24 条第 1 款第(5)项与第 28 条的百分之五以上审批门槛及零分母未定分支；第 24 条其余变更事项（含第(3)项迁址审批，已由 BranchLicensing 核验）不在本模块重复登记。正分母按 5 * total ≤ 100 * shares 精确比较，含本数。"
     supporting := [⟨article24ChangeSource, .relatedProvision,
       "第 24 条第 1 款第(5)项：变更持有资本总额或者股份总额百分之五以上的股东，须经国务院银行业监督管理机构批准。"⟩]
     assumptions := ["shareholdingTrigger 与 changeTrigger 的两个参数同单位：第一个参数为持有（或变更、购买）的资本/股份额，第二个参数为资本总额或股份总额。第二个参数为零时返回 none，不判为达标。"]
     externalFacts := ["实际持股、变更或购买比例及分母是否为正；机关审批程序。"] },
   moduleJudgments⟩

/-! ## 百分之五股份与变更审批触发 -/

theorem shareholding_percent_value : moduleJudgments.shareholdingPercent = 5 := rfl
theorem share_change_percent_value : moduleJudgments.shareChangePercent = 5 := rfl

theorem shareholding_iff (shares total : Nat) (htotal : 0 < total) :
    moduleJudgments.shareholdingTrigger shares total = some true ↔
      5 * total ≤ 100 * shares := by
  have hne : total ≠ 0 := Nat.ne_of_gt htotal
  simp [moduleJudgments, hne]

theorem shareholding_false_iff (shares total : Nat) (htotal : 0 < total) :
    moduleJudgments.shareholdingTrigger shares total = some false ↔
      ¬ 5 * total ≤ 100 * shares := by
  have hne : total ≠ 0 := Nat.ne_of_gt htotal
  simp [moduleJudgments, hne]

theorem shareholding_zero_denominator (shares : Nat) :
    moduleJudgments.shareholdingTrigger shares 0 = none := by
  simp [moduleJudgments]

theorem shareholding_zero_denominator_not_true (shares : Nat) :
    moduleJudgments.shareholdingTrigger shares 0 ≠ some true := by
  rw [shareholding_zero_denominator]
  decide

theorem shareholding_monotone_shares (a b total : Nat) (htotal : 0 < total) (h : a ≤ b)
    (ha : moduleJudgments.shareholdingTrigger a total = some true) :
    moduleJudgments.shareholdingTrigger b total = some true := by
  have h1 : 5 * total ≤ 100 * a := (shareholding_iff a total htotal).1 ha
  exact (shareholding_iff b total htotal).2 (Nat.le_trans h1 (Nat.mul_le_mul_left 100 h))

theorem change_iff (shares total : Nat) (htotal : 0 < total) :
    moduleJudgments.changeTrigger shares total = some true ↔
      5 * total ≤ 100 * shares := by
  have hne : total ≠ 0 := Nat.ne_of_gt htotal
  simp [moduleJudgments, hne]

theorem change_false_iff (shares total : Nat) (htotal : 0 < total) :
    moduleJudgments.changeTrigger shares total = some false ↔
      ¬ 5 * total ≤ 100 * shares := by
  have hne : total ≠ 0 := Nat.ne_of_gt htotal
  simp [moduleJudgments, hne]

theorem change_zero_denominator (shares : Nat) :
    moduleJudgments.changeTrigger shares 0 = none := by
  simp [moduleJudgments]

theorem change_zero_denominator_not_true (shares : Nat) :
    moduleJudgments.changeTrigger shares 0 ≠ some true := by
  rw [change_zero_denominator]
  decide

theorem change_monotone_shares (a b total : Nat) (htotal : 0 < total) (h : a ≤ b)
    (ha : moduleJudgments.changeTrigger a total = some true) :
    moduleJudgments.changeTrigger b total = some true := by
  have h1 : 5 * total ≤ 100 * a := (change_iff a total htotal).1 ha
  exact (change_iff b total htotal).2 (Nat.le_trans h1 (Nat.mul_le_mul_left 100 h))

/-- 有效边界：5/100 达标；4/100、5/101、0/100 不达标；零分母 0/0、1/0 均未定。 -/
theorem shareholding_boundary_witnesses :
    moduleJudgments.shareholdingTrigger 5 100 = some true ∧
    moduleJudgments.shareholdingTrigger 4 100 = some false ∧
    moduleJudgments.shareholdingTrigger 5 101 = some false ∧
    moduleJudgments.shareholdingTrigger 0 100 = some false ∧
    moduleJudgments.shareholdingTrigger 0 0 = none ∧
    moduleJudgments.shareholdingTrigger 1 0 = none := by
  decide

theorem change_boundary_witnesses :
    moduleJudgments.changeTrigger 5 100 = some true ∧
    moduleJudgments.changeTrigger 4 100 = some false ∧
    moduleJudgments.changeTrigger 5 101 = some false ∧
    moduleJudgments.changeTrigger 0 100 = some false ∧
    moduleJudgments.changeTrigger 0 0 = none ∧
    moduleJudgments.changeTrigger 1 0 = none := by
  decide

theorem change_and_shareholding_agree (shares total : Nat) :
    moduleJudgments.changeTrigger shares total = moduleJudgments.shareholdingTrigger shares total := rfl

end CnLaw.Semantics.CommercialBankEntry
