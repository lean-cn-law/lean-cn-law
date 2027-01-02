import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百五十九条：虚假出资、抽逃出资罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第一百五十九条：

第一款：公司发起人、股东违反公司法的规定未交付货币、实物或者未转移财产权，虚假出资，或者在公司成立后又抽逃其出资，数额巨大、后果严重或者有其他严重情节的，处五年以下有期徒刑或者拘役，并处或者单处虚假出资金额或者抽逃出资金额百分之二以上百分之十以下罚金。

第二款：单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑或者拘役。

本模块按「构成要件 → 有期徒刑幅度 → 罚金比例幅度」核验第159条：
构成要件为“公司发起人、股东 ∧ 违反公司法的规定虚假出资或者抽逃其出资（聚合条文明列的行为方式） ∧ （数额巨大、后果严重或者有其他严重情节）”；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月）；拘役不在本模型；
罚金幅度为“虚假出资金额或者抽逃出资金额百分之二以上百分之十以下”，即 100 × 罚金 ≥ 2 × 基数额 ∧ 100 × 罚金 ≤ 10 × 基数额（以分为单位）。
第二款单位犯罪与对单位判处罚金、直接负责的主管人员和其他直接责任人员的处理不在本模型。

本模块不认定立法缺陷。“违反公司法的规定”“未交付货币、实物或者未转移财产权”“虚假出资”“抽逃出资”“数额巨大、后果严重或者有其他严重情节”
的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalFalseCapitalContribution

open CnLaw CnLaw.Organization

/-! ## 一、第159条第一款：虚假出资、抽逃出资罪的构成要件 -/

@[legal_model] structure FalseCapitalContributionFacts where
  /-- 公司发起人、股东。 -/
  isIncorporatorOrShareholder : FactStatus
  /-- 违反公司法的规定未交付货币、实物或者未转移财产权，虚假出资，或者在公司成立后又抽逃其出资（聚合条文明列的行为方式）。 -/
  falseContributionOrWithdrawal : FactStatus
  /-- 数额巨大、后果严重或者有其他严重情节（聚合条文明列的三种情形）。 -/
  amountHugeOrSeriousConsequences : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art159Elements :
    LegalModel (FalseCapitalContributionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 159 "1"
       "公司发起人、股东违反公司法的规定未交付货币、实物或者未转移财产权，虚假出资，或者在公司成立后又抽逃其出资，数额巨大、后果严重或者有其他严重情节的，处五年以下有期徒刑或者拘役，并处或者单处虚假出资金额或者抽逃出资金额百分之二以上百分之十以下罚金。"
     methods := [.literal]
     conclusion := "公司发起人、股东 ∧ 实施虚假出资或者抽逃出资行为 ∧ （数额巨大、后果严重或者有其他严重情节）的，第159条第一款虚假出资、抽逃出资罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第159条第一款的构成要件：“公司发起人、股东”“违反公司法的规定”“虚假出资”“抽逃出资”“数额巨大、后果严重或者有其他严重情节”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否公司发起人、股东，是否虚假出资或者抽逃出资，是否数额巨大、后果严重或者有其他严重情节。"] },
   fun f =>
     (f.isIncorporatorOrShareholder.and f.falseContributionOrWithdrawal).and
       f.amountHugeOrSeriousConsequences⟩

theorem art159_elements_iff (f : FalseCapitalContributionFacts) :
    art159Elements.expected f = .established ↔
      (f.isIncorporatorOrShareholder = .established ∧
        f.falseContributionOrWithdrawal = .established ∧
        f.amountHugeOrSeriousConsequences = .established) := by
  unfold art159Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art159_elements_negated_iff (f : FalseCapitalContributionFacts) :
    art159Elements.expected f = .negated ↔
      (f.isIncorporatorOrShareholder = .negated ∨
        f.falseContributionOrWithdrawal = .negated ∨
        f.amountHugeOrSeriousConsequences = .negated) := by
  unfold art159Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art159_elements_edges :
    art159Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art159Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art159Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art159Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art159Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art159Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第159条有期徒刑幅度：五年以下 = 6–60 个月（第45条、第99条） -/

@[legal_model] structure FalseCapitalContributionFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art159FixedTermBounds :
    LegalModel (FalseCapitalContributionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 159 "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第159条五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第159条“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第159条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art159_fixed_term_bounds_iff (f : FalseCapitalContributionFixedTermFacts) :
    art159FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art159FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art159_fixed_term_bounds_negated_iff (f : FalseCapitalContributionFixedTermFacts) :
    art159FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art159FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art159_fixed_term_bounds_edges :
    art159FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art159FixedTermBounds.expected ⟨6⟩ = .established ∧
    art159FixedTermBounds.expected ⟨60⟩ = .established ∧
    art159FixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

/-! ## 三、第159条罚金比例幅度：虚假出资金额或者抽逃出资金额百分之二以上百分之十以下 -/

@[legal_model] structure FalseCapitalContributionFineFacts where
  /-- 虚假出资或者抽逃出资的金额（分，1 元 = 100 分）。 -/
  baseAmountFen : Nat
  /-- 拟判处的罚金数额（分）。 -/
  fineFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art159FineBounds :
    LegalModel (FalseCapitalContributionFineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 159 "1"
       "并处或者单处虚假出资金额或者抽逃出资金额百分之二以上百分之十以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故罚金比例为包含 2% 与 10% 的闭区间。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第159条罚金数额须满足：100 × 罚金 ≥ 2 × 虚假出资金额或者抽逃出资金额 ∧ 100 × 罚金 ≤ 10 × 虚假出资金额或者抽逃出资金额（即 2% 至 10%，含两端，以分为单位）。"
     scopeNote := "只核第159条罚金占虚假出资金额或者抽逃出资金额 2% 至 10% 的闭区间比例约束（第99条以上以下包括本数）；并处或者单处罚金的选择不在本模型。"
     assumptions := ["金额以分表示（1 元 = 100 分）。"]
     externalFacts := ["虚假出资或者抽逃出资的金额（分），拟判处的罚金数额（分）。"] },
   fun f =>
     FactStatus.ofBool (decide (2 * f.baseAmountFen ≤ 100 * f.fineFen ∧
       100 * f.fineFen ≤ 10 * f.baseAmountFen))⟩

theorem art159_fine_bounds_iff (f : FalseCapitalContributionFineFacts) :
    art159FineBounds.expected f = .established ↔
      2 * f.baseAmountFen ≤ 100 * f.fineFen ∧
        100 * f.fineFen ≤ 10 * f.baseAmountFen := by
  unfold art159FineBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art159_fine_bounds_negated_iff (f : FalseCapitalContributionFineFacts) :
    art159FineBounds.expected f = .negated ↔
      100 * f.fineFen < 2 * f.baseAmountFen ∨
        10 * f.baseAmountFen < 100 * f.fineFen := by
  unfold art159FineBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art159_fine_bounds_edges :
    art159FineBounds.expected ⟨10_000_000, 199_999⟩ = .negated ∧
    art159FineBounds.expected ⟨10_000_000, 200_000⟩ = .established ∧
    art159FineBounds.expected ⟨10_000_000, 1_000_000⟩ = .established ∧
    art159FineBounds.expected ⟨10_000_000, 1_000_001⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art159Elements.reading.source.provision.article.base,
        art159Elements.reading.source.provision.paragraph),
      (art159FixedTermBounds.reading.source.provision.article.base,
        art159FixedTermBounds.reading.source.provision.paragraph),
      (art159FineBounds.reading.source.provision.article.base,
        art159FineBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(159, "1"), (159, "1"), (159, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art159FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art159FineBounds.supporting.map
    (fun s => s.provision.article.base) = [99] := rfl

end CnLaw.Semantics.CriminalFalseCapitalContribution
