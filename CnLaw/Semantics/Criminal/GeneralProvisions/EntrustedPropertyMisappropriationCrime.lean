import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百八十五条之一：背信运用受托财产罪、违法运用资金罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第一百八十五条之一：

商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他金融机构，违背受托义务，擅自运用客户资金或者其他委托、信托的财产，情节严重的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处三年以下有期徒刑或者拘役，并处三万元以上三十万元以下罚金；情节特别严重的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金。

社会保障基金管理机构、住房公积金管理机构等公众资金管理机构，以及保险公司、保险资产管理公司、证券投资基金管理公司，违反国家规定运用资金的，对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

本模块按「第一款构成要件 → 两档法定刑 → 有期徒刑幅度 → 罚金幅度 → 第二款构成要件」核验第185条之一：
第一款构成要件：所列金融机构 ∧ 违背受托义务 ∧ 擅自运用客户资金或者其他委托、信托的财产；
两档法定刑：情节严重（未达特别严重）→ 三年以下有期徒刑或者拘役，并处三万元以上三十万元以下罚金；情节特别严重 → 三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金；两档互斥；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6–36 个月；三年以上十年以下 = 36–120 个月）；拘役不在本模型；
罚金幅度依第99条核定（30,000–300,000 元；50,000–500,000 元）；
第二款构成要件：所列公众资金管理机构及金融机构 ∧ 违反国家规定运用资金 → 对其直接负责的主管人员和其他直接责任人员依照前款的规定处罚。

本模块不认定立法缺陷。“违背受托义务”“擅自运用”“情节严重”“情节特别严重”“违反国家规定运用资金”“直接负责的主管人员和其他直接责任人员”的认定与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalEntrustedPropertyMisappropriation

open CnLaw CnLaw.Organization

/-! ## 一、第185条之一第一款：构成要件 -/

@[legal_model] structure EntrustedPropertyFacts where
  /-- 商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他金融机构。 -/
  isListedFinancialInstitution : FactStatus
  /-- 违背受托义务。 -/
  violatesTrusteeDuties : FactStatus
  /-- 擅自运用客户资金或者其他委托、信托的财产。 -/
  usesClientFundsOrTrustedPropertyWithoutAuthorization : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art185_1ParagraphOneElements :
    LegalModel (EntrustedPropertyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 185 1) "1"
       "商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他金融机构，违背受托义务，擅自运用客户资金或者其他委托、信托的财产，情节严重的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处三年以下有期徒刑或者拘役，并处三万元以上三十万元以下罚金；情节特别严重的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金。"
     methods := [.literal]
     conclusion := "所列金融机构 ∧ 违背受托义务 ∧ 擅自运用客户资金或者其他委托、信托的财产的，第185条之一第一款背信运用受托财产罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第185条之一第一款的构成要件：“商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他金融机构”“违背受托义务”“擅自运用客户资金或者其他委托、信托的财产”的认定由外部事实或有权解释核定；单位罚金不在本模型。"
     externalFacts := ["是否属所列金融机构，是否违背受托义务，是否擅自运用客户资金或者其他委托、信托的财产。"] },
   fun f =>
     (f.isListedFinancialInstitution.and f.violatesTrusteeDuties).and
       f.usesClientFundsOrTrustedPropertyWithoutAuthorization⟩

theorem art185_1_paragraph_one_elements_iff (f : EntrustedPropertyFacts) :
    art185_1ParagraphOneElements.expected f = .established ↔
      (f.isListedFinancialInstitution = .established ∧
        f.violatesTrusteeDuties = .established ∧
        f.usesClientFundsOrTrustedPropertyWithoutAuthorization = .established) := by
  unfold art185_1ParagraphOneElements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art185_1_paragraph_one_elements_negated_iff (f : EntrustedPropertyFacts) :
    art185_1ParagraphOneElements.expected f = .negated ↔
      (f.isListedFinancialInstitution = .negated ∨
        f.violatesTrusteeDuties = .negated ∨
        f.usesClientFundsOrTrustedPropertyWithoutAuthorization = .negated) := by
  unfold art185_1ParagraphOneElements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art185_1_paragraph_one_elements_edges :
    art185_1ParagraphOneElements.expected ⟨.established, .established, .established⟩ = .established ∧
    art185_1ParagraphOneElements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art185_1ParagraphOneElements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art185_1ParagraphOneElements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art185_1ParagraphOneElements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art185_1ParagraphOneElements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第185条之一第一款：两档法定刑 -/

@[legal_model] structure EntrustedPropertyPenaltyFacts where
  /-- 第185条之一第一款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第185条之一第一款两档法定刑：第一分量为“情节严重的（未达特别严重），处三年以下有期徒刑或者拘役，并处三万元以上三十万元以下罚金”基本档，
第二分量为“情节特别严重的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金”加重档。 -/
@[legal_model] def art185_1ParagraphOnePenaltyTiers :
    LegalModel (EntrustedPropertyPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 185 1) "1"
       "情节特别严重的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 185 1) "1"
         "情节严重的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处三年以下有期徒刑或者拘役，并处三万元以上三十万元以下罚金",
         .relatedProvision,
         "第185条之一第一款前半句规定基本档：情节严重的，处三年以下有期徒刑或者拘役，并处三万元以上三十万元以下罚金；后半句规定情节特别严重的加重档。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立 ∧ 情节严重 ∧ 未达特别严重的，处三年以下有期徒刑或者拘役，并处三万元以上三十万元以下罚金；构成要件成立 ∧ 情节特别严重的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金；两档互斥。"
     scopeNote := "只核第185条之一第一款基本档与加重档的选择：“情节严重”“情节特别严重”的认定与宣告刑裁量由外部核定；拘役不在本模型。"
     assumptions := ["“情节特别严重”按第185条之一第一款两档法定刑文义视为与“情节严重”互斥的独立档次。"]
     externalFacts := ["第一款构成要件是否成立，是否情节严重，是否情节特别严重。"] },
   fun f =>
     ((f.elementsEstablished.and f.seriousCircumstances).and
        f.especiallySeriousCircumstances.not,
      f.elementsEstablished.and f.especiallySeriousCircumstances)⟩

theorem art185_1_paragraph_one_penalty_tiers_iff (f : EntrustedPropertyPenaltyFacts) :
    ((art185_1ParagraphOnePenaltyTiers.expected f).1 = .established ↔
      (f.elementsEstablished = .established ∧ f.seriousCircumstances = .established ∧
        f.especiallySeriousCircumstances = .negated)) ∧
    ((art185_1ParagraphOnePenaltyTiers.expected f).2 = .established ↔
      (f.elementsEstablished = .established ∧
        f.especiallySeriousCircumstances = .established)) := by
  unfold art185_1ParagraphOnePenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art185_1_paragraph_one_penalty_tiers_negated_iff (f : EntrustedPropertyPenaltyFacts) :
    ((art185_1ParagraphOnePenaltyTiers.expected f).1 = .negated ↔
      (f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated ∨
        f.especiallySeriousCircumstances = .established)) ∧
    ((art185_1ParagraphOnePenaltyTiers.expected f).2 = .negated ↔
      (f.elementsEstablished = .negated ∨
        f.especiallySeriousCircumstances = .negated)) := by
  unfold art185_1ParagraphOnePenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art185_1_paragraph_one_penalty_tiers_exclusive (f : EntrustedPropertyPenaltyFacts) :
    ¬ ((art185_1ParagraphOnePenaltyTiers.expected f).1 = .established ∧
        (art185_1ParagraphOnePenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s t => cases e <;> cases s <;> cases t <;> decide

theorem art185_1_paragraph_one_penalty_tiers_edges :
    (art185_1ParagraphOnePenaltyTiers.expected ⟨.established, .established, .negated⟩).1 = .established ∧
    (art185_1ParagraphOnePenaltyTiers.expected ⟨.established, .established, .negated⟩).2 = .negated ∧
    (art185_1ParagraphOnePenaltyTiers.expected ⟨.established, .established, .established⟩).2 = .established ∧
    (art185_1ParagraphOnePenaltyTiers.expected ⟨.established, .established, .established⟩).1 = .negated ∧
    (art185_1ParagraphOnePenaltyTiers.expected ⟨.established, .negated, .negated⟩).1 = .negated ∧
    (art185_1ParagraphOnePenaltyTiers.expected ⟨.negated, .established, .negated⟩).1 = .negated ∧
    (art185_1ParagraphOnePenaltyTiers.expected ⟨.established, .established, .undetermined⟩).1 = .undetermined ∧
    (art185_1ParagraphOnePenaltyTiers.expected ⟨.established, .established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第185条之一第一款有期徒刑幅度：基本档 6–36 月、加重档 36–120 月（第45条、第99条） -/

@[legal_model] structure EntrustedPropertyFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art185_1BasicFixedTermBounds :
    LegalModel (EntrustedPropertyFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 185 1) "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第185条之一基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第185条之一基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第185条之一基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 3 * 12))⟩

theorem art185_1_basic_fixed_term_bounds_iff (f : EntrustedPropertyFixedTermFacts) :
    art185_1BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 3 * 12 := by
  unfold art185_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art185_1_basic_fixed_term_bounds_negated_iff (f : EntrustedPropertyFixedTermFacts) :
    art185_1BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 3 * 12 < f.sentencedMonths := by
  unfold art185_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art185_1_basic_fixed_term_bounds_edges :
    art185_1BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art185_1BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art185_1BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art185_1BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art185_1AggravatedFixedTermBounds :
    LegalModel (EntrustedPropertyFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 185 1) "1"
       "处三年以上十年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故三年以上十年以下为闭区间 36 至 120 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第185条之一加重档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）。"
     scopeNote := "只核第185条之一加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (3 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 10 * 12))⟩

theorem art185_1_aggravated_fixed_term_bounds_iff (f : EntrustedPropertyFixedTermFacts) :
    art185_1AggravatedFixedTermBounds.expected f = .established ↔
      3 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 10 * 12 := by
  unfold art185_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art185_1_aggravated_fixed_term_bounds_negated_iff (f : EntrustedPropertyFixedTermFacts) :
    art185_1AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 3 * 12 ∨ 10 * 12 < f.sentencedMonths := by
  unfold art185_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art185_1_aggravated_fixed_term_bounds_edges :
    art185_1AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art185_1AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art185_1AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art185_1AggravatedFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

/-! ## 四、第185条之一第一款罚金幅度：基本档 3 万–30 万元、加重档 5 万–50 万元（第99条） -/

@[legal_model] structure EntrustedPropertyFineFacts where
  /-- 拟判处的罚金数额（元）。 -/
  fineYuan : Nat
  deriving DecidableEq, Repr

@[legal_model] def art185_1BasicFineBounds :
    LegalModel (EntrustedPropertyFineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 185 1) "1"
       "并处三万元以上三十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，罚金数额区间为闭区间。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第185条之一基本档罚金数额须在 30,000 元至 300,000 元之间（三万元以上三十万元以下，含本数）。"
     scopeNote := "只核第185条之一基本档罚金的闭区间（第99条以上以下包括本数）。"
     assumptions := ["罚金数额以元表示。"]
     externalFacts := ["拟判处的罚金数额（元）。"] },
   fun f => FactStatus.ofBool (decide (30_000 ≤ f.fineYuan ∧ f.fineYuan ≤ 300_000))⟩

theorem art185_1_basic_fine_bounds_iff (f : EntrustedPropertyFineFacts) :
    art185_1BasicFineBounds.expected f = .established ↔
      30_000 ≤ f.fineYuan ∧ f.fineYuan ≤ 300_000 := by
  unfold art185_1BasicFineBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art185_1_basic_fine_bounds_negated_iff (f : EntrustedPropertyFineFacts) :
    art185_1BasicFineBounds.expected f = .negated ↔
      f.fineYuan < 30_000 ∨ 300_000 < f.fineYuan := by
  unfold art185_1BasicFineBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art185_1_basic_fine_bounds_edges :
    art185_1BasicFineBounds.expected ⟨29_999⟩ = .negated ∧
    art185_1BasicFineBounds.expected ⟨30_000⟩ = .established ∧
    art185_1BasicFineBounds.expected ⟨300_000⟩ = .established ∧
    art185_1BasicFineBounds.expected ⟨300_001⟩ = .negated := by
  decide

@[legal_model] def art185_1AggravatedFineBounds :
    LegalModel (EntrustedPropertyFineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 185 1) "1"
       "并处五万元以上五十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，罚金数额区间为闭区间。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第185条之一加重档罚金数额须在 50,000 元至 500,000 元之间（五万元以上五十万元以下，含本数）。"
     scopeNote := "只核第185条之一加重档罚金的闭区间（第99条以上以下包括本数）。"
     assumptions := ["罚金数额以元表示。"]
     externalFacts := ["拟判处的罚金数额（元）。"] },
   fun f => FactStatus.ofBool (decide (50_000 ≤ f.fineYuan ∧ f.fineYuan ≤ 500_000))⟩

theorem art185_1_aggravated_fine_bounds_iff (f : EntrustedPropertyFineFacts) :
    art185_1AggravatedFineBounds.expected f = .established ↔
      50_000 ≤ f.fineYuan ∧ f.fineYuan ≤ 500_000 := by
  unfold art185_1AggravatedFineBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art185_1_aggravated_fine_bounds_negated_iff (f : EntrustedPropertyFineFacts) :
    art185_1AggravatedFineBounds.expected f = .negated ↔
      f.fineYuan < 50_000 ∨ 500_000 < f.fineYuan := by
  unfold art185_1AggravatedFineBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art185_1_aggravated_fine_bounds_edges :
    art185_1AggravatedFineBounds.expected ⟨49_999⟩ = .negated ∧
    art185_1AggravatedFineBounds.expected ⟨50_000⟩ = .established ∧
    art185_1AggravatedFineBounds.expected ⟨500_000⟩ = .established ∧
    art185_1AggravatedFineBounds.expected ⟨500_001⟩ = .negated := by
  decide

/-! ## 五、第185条之一第二款：公众资金管理机构等违反国家规定运用资金 -/

@[legal_model] structure PublicFundsInstitutionFacts where
  /-- 社会保障基金管理机构、住房公积金管理机构等公众资金管理机构，以及保险公司、保险资产管理公司、证券投资基金管理公司。 -/
  isListedPublicFundsInstitution : FactStatus
  /-- 违反国家规定运用资金。 -/
  violatesStateRegulationsOnFundUse : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art185_1ParagraphTwoElements :
    LegalModel (PublicFundsInstitutionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 185 1) "2"
       "社会保障基金管理机构、住房公积金管理机构等公众资金管理机构，以及保险公司、保险资产管理公司、证券投资基金管理公司，违反国家规定运用资金的，对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "所列公众资金管理机构及金融机构 ∧ 违反国家规定运用资金的，第185条之一第二款对其直接负责的主管人员和其他直接责任人员依照前款的规定处罚的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第185条之一第二款的构成要件：“社会保障基金管理机构、住房公积金管理机构等公众资金管理机构，以及保险公司、保险资产管理公司、证券投资基金管理公司”“违反国家规定运用资金”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属所列公众资金管理机构或金融机构，是否违反国家规定运用资金。"] },
   fun f =>
     f.isListedPublicFundsInstitution.and f.violatesStateRegulationsOnFundUse⟩

theorem art185_1_paragraph_two_elements_iff (f : PublicFundsInstitutionFacts) :
    art185_1ParagraphTwoElements.expected f = .established ↔
      f.isListedPublicFundsInstitution = .established ∧
        f.violatesStateRegulationsOnFundUse = .established := by
  unfold art185_1ParagraphTwoElements
  simp only [FactStatus.and_eq_established_iff]

theorem art185_1_paragraph_two_elements_negated_iff (f : PublicFundsInstitutionFacts) :
    art185_1ParagraphTwoElements.expected f = .negated ↔
      f.isListedPublicFundsInstitution = .negated ∨
        f.violatesStateRegulationsOnFundUse = .negated := by
  unfold art185_1ParagraphTwoElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art185_1_paragraph_two_elements_edges :
    art185_1ParagraphTwoElements.expected ⟨.established, .established⟩ = .established ∧
    art185_1ParagraphTwoElements.expected ⟨.negated, .established⟩ = .negated ∧
    art185_1ParagraphTwoElements.expected ⟨.established, .negated⟩ = .negated ∧
    art185_1ParagraphTwoElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art185_1ParagraphOneElements.reading.source.provision.article,
        art185_1ParagraphOneElements.reading.source.provision.paragraph),
      (art185_1ParagraphOnePenaltyTiers.reading.source.provision.article,
        art185_1ParagraphOnePenaltyTiers.reading.source.provision.paragraph),
      (art185_1BasicFixedTermBounds.reading.source.provision.article,
        art185_1BasicFixedTermBounds.reading.source.provision.paragraph),
      (art185_1AggravatedFixedTermBounds.reading.source.provision.article,
        art185_1AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art185_1BasicFineBounds.reading.source.provision.article,
        art185_1BasicFineBounds.reading.source.provision.paragraph),
      (art185_1AggravatedFineBounds.reading.source.provision.article,
        art185_1AggravatedFineBounds.reading.source.provision.paragraph),
      (art185_1ParagraphTwoElements.reading.source.provision.article,
        art185_1ParagraphTwoElements.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((.inserted 185 1 : ArticleId), "1"), ((.inserted 185 1 : ArticleId), "1"),
       ((.inserted 185 1 : ArticleId), "1"), ((.inserted 185 1 : ArticleId), "1"),
       ((.inserted 185 1 : ArticleId), "1"), ((.inserted 185 1 : ArticleId), "1"),
       ((.inserted 185 1 : ArticleId), "2")] := rfl

-- 核对辅助法源条号（同条基本档、第45条、第99条），防止辅助法源条文错位。
example : art185_1ParagraphOnePenaltyTiers.supporting.map
    (fun s => s.provision.article) = [(.inserted 185 1 : ArticleId)] := rfl
example : art185_1BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art185_1AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art185_1BasicFineBounds.supporting.map
    (fun s => s.provision.article.base) = [99] := rfl
example : art185_1AggravatedFineBounds.supporting.map
    (fun s => s.provision.article.base) = [99] := rfl

end CnLaw.Semantics.CriminalEntrustedPropertyMisappropriation
