import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百五十八条：虚报注册资本罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第一百五十八条：

第一款：申请公司登记使用虚假证明文件或者采取其他欺诈手段虚报注册资本，欺骗公司登记主管部门，取得公司登记，虚报注册资本数额巨大、后果严重或者有其他严重情节的，处三年以下有期徒刑或者拘役，并处或者单处虚报注册资本金额百分之一以上百分之五以下罚金。

第二款：单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处三年以下有期徒刑或者拘役。

本模块按「构成要件 → 有期徒刑幅度 → 罚金比例幅度」核验第158条：
构成要件为“申请公司登记使用虚假证明文件或者采取其他欺诈手段虚报注册资本 ∧ 欺骗公司登记主管部门，取得公司登记 ∧ （虚报注册资本数额巨大、后果严重或者有其他严重情节）”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月）；拘役不在本模型；
罚金幅度为“虚报注册资本金额百分之一以上百分之五以下”，即 100 × 罚金 ≥ 虚报注册资本金额 ∧ 100 × 罚金 ≤ 5 × 虚报注册资本金额（以分为单位）。
第二款单位犯罪与对单位判处罚金、直接负责的主管人员和其他直接责任人员的处理不在本模型。

本模块不认定立法缺陷。“虚假证明文件”“其他欺诈手段”“公司登记主管部门”“取得公司登记”“数额巨大、后果严重或者有其他严重情节”
的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalFalseRegisteredCapital

open CnLaw CnLaw.Organization

/-! ## 一、第158条第一款：虚报注册资本罪的构成要件 -/

@[legal_model] structure FalseRegisteredCapitalFacts where
  /-- 申请公司登记使用虚假证明文件或者采取其他欺诈手段虚报注册资本。 -/
  usesFalseDocumentsOrFraudToFalselyReportCapital : FactStatus
  /-- 欺骗公司登记主管部门，取得公司登记。 -/
  deceivesRegistrationAuthorityAndObtainsRegistration : FactStatus
  /-- 虚报注册资本数额巨大、后果严重或者有其他严重情节（聚合条文明列的三种情形）。 -/
  amountHugeOrSeriousConsequences : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art158Elements :
    LegalModel (FalseRegisteredCapitalFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 158 "1"
       "申请公司登记使用虚假证明文件或者采取其他欺诈手段虚报注册资本，欺骗公司登记主管部门，取得公司登记，虚报注册资本数额巨大、后果严重或者有其他严重情节的，处三年以下有期徒刑或者拘役，并处或者单处虚报注册资本金额百分之一以上百分之五以下罚金。"
     methods := [.literal]
     conclusion := "使用虚假证明文件或者采取其他欺诈手段虚报注册资本 ∧ 欺骗公司登记主管部门并取得公司登记 ∧ （虚报注册资本数额巨大、后果严重或者有其他严重情节）的，第158条第一款虚报注册资本罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第158条第一款的构成要件：“虚假证明文件”“其他欺诈手段”“公司登记主管部门”“数额巨大、后果严重或者有其他严重情节”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否使用虚假证明文件或者采取其他欺诈手段虚报注册资本，是否欺骗公司登记主管部门并取得公司登记，是否数额巨大、后果严重或者有其他严重情节。"] },
   fun f =>
     (f.usesFalseDocumentsOrFraudToFalselyReportCapital.and
       f.deceivesRegistrationAuthorityAndObtainsRegistration).and
       f.amountHugeOrSeriousConsequences⟩

theorem art158_elements_iff (f : FalseRegisteredCapitalFacts) :
    art158Elements.expected f = .established ↔
      (f.usesFalseDocumentsOrFraudToFalselyReportCapital = .established ∧
        f.deceivesRegistrationAuthorityAndObtainsRegistration = .established ∧
        f.amountHugeOrSeriousConsequences = .established) := by
  unfold art158Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art158_elements_negated_iff (f : FalseRegisteredCapitalFacts) :
    art158Elements.expected f = .negated ↔
      (f.usesFalseDocumentsOrFraudToFalselyReportCapital = .negated ∨
        f.deceivesRegistrationAuthorityAndObtainsRegistration = .negated ∨
        f.amountHugeOrSeriousConsequences = .negated) := by
  unfold art158Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art158_elements_edges :
    art158Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art158Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art158Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art158Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art158Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art158Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第158条有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure FalseRegisteredCapitalFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art158FixedTermBounds :
    LegalModel (FalseRegisteredCapitalFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 158 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第158条三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第158条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第158条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art158_fixed_term_bounds_iff (f : FalseRegisteredCapitalFixedTermFacts) :
    art158FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art158FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art158_fixed_term_bounds_negated_iff (f : FalseRegisteredCapitalFixedTermFacts) :
    art158FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art158FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art158_fixed_term_bounds_edges :
    art158FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art158FixedTermBounds.expected ⟨6⟩ = .established ∧
    art158FixedTermBounds.expected ⟨36⟩ = .established ∧
    art158FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

/-! ## 三、第158条罚金比例幅度：虚报注册资本金额百分之一以上百分之五以下 -/

@[legal_model] structure FalseRegisteredCapitalFineFacts where
  /-- 虚报注册资本金额（分，1 元 = 100 分）。 -/
  reportedCapitalFen : Nat
  /-- 拟判处的罚金数额（分）。 -/
  fineFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art158FineBounds :
    LegalModel (FalseRegisteredCapitalFineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 158 "1"
       "并处或者单处虚报注册资本金额百分之一以上百分之五以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故罚金比例为包含 1% 与 5% 的闭区间。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第158条罚金数额须满足：100 × 罚金 ≥ 虚报注册资本金额 ∧ 100 × 罚金 ≤ 5 × 虚报注册资本金额（即虚报注册资本金额的 1% 至 5%，含两端，以分为单位）。"
     scopeNote := "只核第158条罚金占虚报注册资本金额 1% 至 5% 的闭区间比例约束（第99条以上以下包括本数）；并处或者单处罚金的选择不在本模型。"
     assumptions := ["金额以分表示（1 元 = 100 分）。"]
     externalFacts := ["虚报注册资本金额（分），拟判处的罚金数额（分）。"] },
   fun f =>
     FactStatus.ofBool (decide (f.reportedCapitalFen ≤ 100 * f.fineFen ∧
       100 * f.fineFen ≤ 5 * f.reportedCapitalFen))⟩

theorem art158_fine_bounds_iff (f : FalseRegisteredCapitalFineFacts) :
    art158FineBounds.expected f = .established ↔
      f.reportedCapitalFen ≤ 100 * f.fineFen ∧
        100 * f.fineFen ≤ 5 * f.reportedCapitalFen := by
  unfold art158FineBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art158_fine_bounds_negated_iff (f : FalseRegisteredCapitalFineFacts) :
    art158FineBounds.expected f = .negated ↔
      100 * f.fineFen < f.reportedCapitalFen ∨
        5 * f.reportedCapitalFen < 100 * f.fineFen := by
  unfold art158FineBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art158_fine_bounds_edges :
    art158FineBounds.expected ⟨10_000_000, 99_999⟩ = .negated ∧
    art158FineBounds.expected ⟨10_000_000, 100_000⟩ = .established ∧
    art158FineBounds.expected ⟨10_000_000, 500_000⟩ = .established ∧
    art158FineBounds.expected ⟨10_000_000, 500_001⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art158Elements.reading.source.provision.article.base,
        art158Elements.reading.source.provision.paragraph),
      (art158FixedTermBounds.reading.source.provision.article.base,
        art158FixedTermBounds.reading.source.provision.paragraph),
      (art158FineBounds.reading.source.provision.article.base,
        art158FineBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(158, "1"), (158, "1"), (158, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art158FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art158FineBounds.supporting.map
    (fun s => s.provision.article.base) = [99] := rfl

end CnLaw.Semantics.CriminalFalseRegisteredCapital
