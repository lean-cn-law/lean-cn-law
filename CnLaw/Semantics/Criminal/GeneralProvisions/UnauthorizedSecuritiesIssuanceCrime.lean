import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百七十九条：擅自发行股票、公司、企业债券罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三章第四节
破坏金融管理秩序罪：
第一百七十九条第一款：未经国家有关主管部门批准，擅自发行股票或者公司、企业债券，
数额巨大、后果严重或者有其他严重情节的，处五年以下有期徒刑或者拘役，并处或者单处非法募集
资金金额百分之一以上百分之五以下罚金。
第二款：单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，
处五年以下有期徒刑或者拘役。

本模块核验第179条两款：第一款构成要件（未经国家有关主管部门批准 ∧ （擅自发行股票 ∨
擅自发行公司、企业债券） ∧ （数额巨大 ∨ 后果严重 ∨ 有其他严重情节））、有期徒刑幅度
（五年以下 = 6–60 个月，第45条、第99条）、罚金按非法募集资金金额百分之一以上百分之五以下
（以整数分交叉相乘不等式精确核验）；第二款单位犯罪的双罚转致与直接负责的主管人员和其他
直接责任人员有期徒刑幅度（五年以下 = 6–60 个月）。

本模块不认定立法缺陷。“未经国家有关主管部门批准”“擅自发行”“股票”“公司、企业债券”
“数额巨大”“后果严重”“有其他严重情节”“非法募集资金金额”“单位”“直接负责的主管人员
和其他直接责任人员”的认定（含具体数额标准），拘役、罚金数额的裁量、“并处或者单处”的具体
适用、对单位判处罚金的幅度、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalUnauthorizedSecuritiesIssuance

open CnLaw CnLaw.Organization

/-! ## 一、第179条第1款：擅自发行股票、公司、企业债券罪的构成要件 -/

@[legal_model] structure Art179ElementsFacts where
  /-- 未经国家有关主管部门批准。 -/
  withoutApproval : FactStatus
  /-- 擅自发行股票。 -/
  issuesStocks : FactStatus
  /-- 擅自发行公司、企业债券。 -/
  issuesCompanyEnterpriseBonds : FactStatus
  /-- 数额巨大。 -/
  amountHuge : FactStatus
  /-- 后果严重。 -/
  seriousConsequences : FactStatus
  /-- 有其他严重情节。 -/
  otherSeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art179Elements :
    LegalModel (Art179ElementsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 179 "1"
       "未经国家有关主管部门批准，擅自发行股票或者公司、企业债券，数额巨大、后果严重或者有其他严重情节的"
     methods := [.literal]
     conclusion := "未经国家有关主管部门批准，擅自发行股票或者公司、企业债券，数额巨大或者后果严重或者有其他严重情节的，第179条第1款擅自发行股票、公司、企业债券罪构成要件成立；批准要件、发行行为（股票或公司、企业债券）或严重性要件（数额巨大或后果严重或其他严重情节）任一不成立的不成立。"
     scopeNote := "只核第179条第1款构成要件：未经国家有关主管部门批准 ∧ （擅自发行股票 ∨ 擅自发行公司、企业债券） ∧ （数额巨大 ∨ 后果严重 ∨ 有其他严重情节）；“未经国家有关主管部门批准”“擅自发行”“股票”“公司、企业债券”“数额巨大”“后果严重”“有其他严重情节”的认定（含具体数额标准）由外部事实或有权解释核定。"
     externalFacts := ["是否未经国家有关主管部门批准，是否擅自发行股票，是否擅自发行公司、企业债券，是否数额巨大，是否后果严重，是否有其他严重情节。"] },
   fun f => f.withoutApproval.and
     ((f.issuesStocks.or f.issuesCompanyEnterpriseBonds).and
       (f.amountHuge.or (f.seriousConsequences.or f.otherSeriousCircumstances)))⟩

theorem art179_elements_iff (f : Art179ElementsFacts) :
    art179Elements.expected f = .established ↔
      f.withoutApproval = .established ∧
        (f.issuesStocks = .established ∨ f.issuesCompanyEnterpriseBonds = .established) ∧
          (f.amountHuge = .established ∨ f.seriousConsequences = .established ∨
            f.otherSeriousCircumstances = .established) := by
  unfold art179Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art179_elements_negated_iff (f : Art179ElementsFacts) :
    art179Elements.expected f = .negated ↔
      f.withoutApproval = .negated ∨
        (f.issuesStocks = .negated ∧ f.issuesCompanyEnterpriseBonds = .negated) ∨
          (f.amountHuge = .negated ∧ f.seriousConsequences = .negated ∧
            f.otherSeriousCircumstances = .negated) := by
  unfold art179Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art179_elements_edges :
    art179Elements.expected ⟨.established, .established, .negated, .negated, .negated, .established⟩ =
        .established ∧
    art179Elements.expected ⟨.established, .negated, .established, .established, .negated, .negated⟩ =
        .established ∧
    art179Elements.expected ⟨.established, .established, .negated, .negated, .established, .negated⟩ =
        .established ∧
    art179Elements.expected ⟨.negated, .established, .established, .established, .established, .established⟩ =
        .negated ∧
    art179Elements.expected ⟨.established, .negated, .negated, .established, .established, .established⟩ =
        .negated ∧
    art179Elements.expected ⟨.established, .established, .negated, .negated, .negated, .negated⟩ =
        .negated ∧
    art179Elements.expected ⟨.established, .established, .negated, .negated, .undetermined, .negated⟩ =
        .undetermined ∧
    art179Elements.expected ⟨.undetermined, .established, .negated, .established, .negated, .negated⟩ =
        .undetermined := by
  decide

/-! ## 二、第179条第1款有期徒刑幅度：五年以下 = 6–60 个月（第45条、第99条） -/

@[legal_model] structure Art179FixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art179FixedTermBounds :
    LegalModel (Art179FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 179 "1"
       "处五年以下有期徒刑或者拘役，并处或者单处非法募集资金金额百分之一以上百分之五以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第179条“五年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第179条第1款“五年以下有期徒刑或者拘役”的有期徒刑部分月数须在 6 至 60 个月之间（含本数）；拘役、罚金不在本模型。"
     scopeNote := "只核第179条第1款有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art179_fixed_term_bounds_iff (f : Art179FixedTermFacts) :
    art179FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art179FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art179_fixed_term_bounds_negated_iff (f : Art179FixedTermFacts) :
    art179FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art179FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art179_fixed_term_bounds_edges :
    art179FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art179FixedTermBounds.expected ⟨6⟩ = .established ∧
    art179FixedTermBounds.expected ⟨60⟩ = .established ∧
    art179FixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

/-! ## 三、第179条第1款罚金：非法募集资金金额百分之一以上百分之五以下 -/

@[legal_model] structure Art179FineFacts where
  /-- 非法募集资金金额（单位：分，1元=100分）。 -/
  illegalFundsFen : Nat
  /-- 拟判处的罚金（单位：分，1元=100分）。 -/
  fineFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art179FineRange :
    LegalModel (Art179FineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 179 "1"
       "并处或者单处非法募集资金金额百分之一以上百分之五以下罚金"
     methods := [.literal]
     conclusion := "第179条第1款罚金须在非法募集资金金额的百分之一以上百分之五以下：非法募集资金金额 ≤ 100 × 罚金 ∧ 100 × 罚金 ≤ 5 × 非法募集资金金额（含本数，以整数分交叉相乘精确表示）；非法募集资金金额为 0 分时仅罚金 0 分成立。"
     scopeNote := "只核第179条第1款罚金与非法募集资金金额的百分比区间（第99条“以上”“以下”包括本数）；“并处或者单处”的具体适用、非法募集资金金额的计算口径与宣告刑裁量不在本模型。"
     assumptions := ["非法募集资金金额与罚金均以整数分表示，1元=100分；百分比关系以交叉相乘整数不等式核验，无浮点近似。"]
     externalFacts := ["非法募集资金金额（分），法院拟判处的罚金金额（分）。"] },
   fun f => FactStatus.ofBool (decide (f.illegalFundsFen ≤ 100 * f.fineFen ∧
     100 * f.fineFen ≤ 5 * f.illegalFundsFen))⟩

theorem art179_fine_range_iff (f : Art179FineFacts) :
    art179FineRange.expected f = .established ↔
      f.illegalFundsFen ≤ 100 * f.fineFen ∧ 100 * f.fineFen ≤ 5 * f.illegalFundsFen := by
  unfold art179FineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art179_fine_range_negated_iff (f : Art179FineFacts) :
    art179FineRange.expected f = .negated ↔
      100 * f.fineFen < f.illegalFundsFen ∨ 5 * f.illegalFundsFen < 100 * f.fineFen := by
  unfold art179FineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art179_fine_range_edges :
    art179FineRange.expected ⟨100_000, 999⟩ = .negated ∧
    art179FineRange.expected ⟨100_000, 1_000⟩ = .established ∧
    art179FineRange.expected ⟨100_000, 5_000⟩ = .established ∧
    art179FineRange.expected ⟨100_000, 5_001⟩ = .negated ∧
    art179FineRange.expected ⟨0, 0⟩ = .established ∧
    art179FineRange.expected ⟨0, 1⟩ = .negated ∧
    art179FineRange.expected ⟨20, 1⟩ = .established ∧
    art179FineRange.expected ⟨19, 1⟩ = .negated := by
  decide

/-! ## 四、第179条第2款：单位犯罪的双罚转致与责任人员有期徒刑幅度 -/

@[legal_model] structure Art179UnitCrimeFacts where
  /-- 单位。 -/
  isUnit : FactStatus
  /-- 犯第179条第1款之罪。 -/
  commitsPara1Crime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art179UnitCrime :
    LegalModel (Art179UnitCrimeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 179 "2"
       "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "单位犯第179条第1款之罪的，第179条第2款成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑或者拘役。"
     scopeNote := "只核第179条第2款的适用条件：单位 ∧ 犯第179条第1款罪；“单位”“直接负责的主管人员和其他直接责任人员”的认定与对单位判处罚金的数额由外部规范或事实核定。"
     externalFacts := ["是否为单位，是否犯第179条第1款之罪。"] },
   fun f => f.isUnit.and f.commitsPara1Crime⟩

theorem art179_unit_crime_iff (f : Art179UnitCrimeFacts) :
    art179UnitCrime.expected f = .established ↔
      f.isUnit = .established ∧ f.commitsPara1Crime = .established := by
  unfold art179UnitCrime
  simp only [FactStatus.and_eq_established_iff]

theorem art179_unit_crime_negated_iff (f : Art179UnitCrimeFacts) :
    art179UnitCrime.expected f = .negated ↔
      f.isUnit = .negated ∨ f.commitsPara1Crime = .negated := by
  unfold art179UnitCrime
  simp only [FactStatus.and_eq_negated_iff]

theorem art179_unit_crime_edges :
    art179UnitCrime.expected ⟨.established, .established⟩ = .established ∧
    art179UnitCrime.expected ⟨.negated, .established⟩ = .negated ∧
    art179UnitCrime.expected ⟨.established, .negated⟩ = .negated ∧
    art179UnitCrime.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] def art179UnitResponsibleFixedTermBounds :
    LegalModel (Art179FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 179 "2"
       "对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第179条第2款责任人员“五年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第179条第2款单位犯罪中直接负责的主管人员和其他直接责任人员“处五年以下有期徒刑或者拘役”的有期徒刑部分月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第179条第2款对直接负责的主管人员和其他直接责任人员“五年以下有期徒刑或者拘役”的有期徒刑闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役与宣告刑裁量不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art179_unit_responsible_fixed_term_bounds_iff (f : Art179FixedTermFacts) :
    art179UnitResponsibleFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art179UnitResponsibleFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art179_unit_responsible_fixed_term_bounds_negated_iff (f : Art179FixedTermFacts) :
    art179UnitResponsibleFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art179UnitResponsibleFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art179_unit_responsible_fixed_term_bounds_edges :
    art179UnitResponsibleFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art179UnitResponsibleFixedTermBounds.expected ⟨6⟩ = .established ∧
    art179UnitResponsibleFixedTermBounds.expected ⟨60⟩ = .established ∧
    art179UnitResponsibleFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art179Elements.reading.source.provision.article.base,
        art179Elements.reading.source.provision.paragraph),
      (art179FixedTermBounds.reading.source.provision.article.base,
        art179FixedTermBounds.reading.source.provision.paragraph),
      (art179FineRange.reading.source.provision.article.base,
        art179FineRange.reading.source.provision.paragraph),
      (art179UnitCrime.reading.source.provision.article.base,
        art179UnitCrime.reading.source.provision.paragraph),
      (art179UnitResponsibleFixedTermBounds.reading.source.provision.article.base,
        art179UnitResponsibleFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(179, "1"), (179, "1"), (179, "1"), (179, "2"), (179, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art179FixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art179UnitResponsibleFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl

end CnLaw.Semantics.CriminalUnauthorizedSecuritiesIssuance
