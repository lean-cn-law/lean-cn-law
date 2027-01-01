import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百八十五条之一：背信运用受托财产罪、违法运用资金罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第一百八十五条之一：

商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他金融机构，违背受托义务，擅自运用客户资金或者其他委托、信托的财产，情节严重的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处三年以下有期徒刑或者拘役，并处三万元以上三十万元以下罚金；情节特别严重的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金。

社会保障基金管理机构、住房公积金管理机构等公众资金管理机构，以及保险公司、保险资产管理公司、证券投资基金管理公司，违反国家规定运用资金的，对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

两款均核对主体、行为及至少达到“情节严重”的条件。第一款对单位和责任人员实行双罚，第二款仅处罚责任人员。
第二款的情节门槛是对“依照前款的规定处罚”的体系解释，需法学复核。两款责任人员共用第一款的分档规则。
基本档可处有期徒刑或者拘役，加重档处有期徒刑，均并处罚金。只计算通常有期徒刑的月数与责任人员以分计的罚金。
单位罚金数额、拘役期限、第45条但书所涉情形均不在计算范围内。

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
  /-- 情节至少达到严重程度，含特别严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art185_1ParagraphOneElements :
    LegalModel (EntrustedPropertyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 185 1) "1"
       "商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他金融机构，违背受托义务，擅自运用客户资金或者其他委托、信托的财产，情节严重的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处三年以下有期徒刑或者拘役，并处三万元以上三十万元以下罚金；情节特别严重的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金。"
     methods := [.literal]
     conclusion := "所列金融机构违背受托义务，擅自运用客户资金或者其他委托、信托的财产，且情节严重时，第一款要件成立。任一项被否定则要件不成立。"
     scopeNote := "第一款实行双罚制。对单位判处罚金，另对直接负责的主管人员和其他直接责任人员分档处罚。单位罚金数额不适用下列个人罚金区间。"
     externalFacts := ["机构属性、受托义务及其违反、擅自运用财产、情节是否达到严重程度，均由外部核定。"] },
   fun f =>
     ((f.isListedFinancialInstitution.and f.violatesTrusteeDuties).and
       f.usesClientFundsOrTrustedPropertyWithoutAuthorization).and f.seriousCircumstances⟩

theorem art185_1_paragraph_one_elements_iff (f : EntrustedPropertyFacts) :
    art185_1ParagraphOneElements.expected f = .established ↔
      (f.isListedFinancialInstitution = .established ∧
        f.violatesTrusteeDuties = .established ∧
        f.usesClientFundsOrTrustedPropertyWithoutAuthorization = .established ∧
        f.seriousCircumstances = .established) := by
  unfold art185_1ParagraphOneElements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art185_1_paragraph_one_elements_negated_iff (f : EntrustedPropertyFacts) :
    art185_1ParagraphOneElements.expected f = .negated ↔
      (f.isListedFinancialInstitution = .negated ∨
        f.violatesTrusteeDuties = .negated ∨
        f.usesClientFundsOrTrustedPropertyWithoutAuthorization = .negated ∨
        f.seriousCircumstances = .negated) := by
  unfold art185_1ParagraphOneElements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art185_1_paragraph_one_elements_edges :
    art185_1ParagraphOneElements.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art185_1ParagraphOneElements.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art185_1ParagraphOneElements.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art185_1ParagraphOneElements.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art185_1ParagraphOneElements.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art185_1ParagraphOneElements.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined ∧
    art185_1ParagraphOneElements.expected ⟨.established, .established, .established, .undetermined⟩ = .undetermined ∧
    art185_1ParagraphOneElements.expected ⟨.undetermined, .established, .established, .negated⟩ = .negated := by
  decide

/-! ## 二、第185条之一第一款：两档法定刑 -/

@[legal_model] structure EntrustedPropertyPenaltyFacts where
  /-- 第一款或第二款要件模型的输出，已包含情节严重的门槛。 -/
  elementsEstablished : FactStatus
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
     conclusion := "相应款的要件成立且未达特别严重时适用基本档。要件成立且情节特别严重时适用加重档。两档互斥。"
     scopeNote := "两款责任人员共用第一款的两档法定刑。第一款还对单位判处罚金，第二款只处罚责任人员。本模型不计算单位罚金和拘役期限。"
     assumptions := ["要件模型中的情节严重指至少达到严重程度。分档时再区分是否特别严重。"]
     externalFacts := ["相应款要件的核验结果、情节是否特别严重。"] },
   fun f =>
     (f.elementsEstablished.and f.especiallySeriousCircumstances.not,
      f.elementsEstablished.and f.especiallySeriousCircumstances)⟩

theorem art185_1_paragraph_one_penalty_tiers_iff (f : EntrustedPropertyPenaltyFacts) :
    ((art185_1ParagraphOnePenaltyTiers.expected f).1 = .established ↔
      (f.elementsEstablished = .established ∧
        f.especiallySeriousCircumstances = .negated)) ∧
    ((art185_1ParagraphOnePenaltyTiers.expected f).2 = .established ↔
      (f.elementsEstablished = .established ∧
        f.especiallySeriousCircumstances = .established)) := by
  unfold art185_1ParagraphOnePenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art185_1_paragraph_one_penalty_tiers_negated_iff (f : EntrustedPropertyPenaltyFacts) :
    ((art185_1ParagraphOnePenaltyTiers.expected f).1 = .negated ↔
      (f.elementsEstablished = .negated ∨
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
  | mk e t => cases e <;> cases t <;> decide

theorem art185_1_paragraph_one_penalty_tiers_edges :
    art185_1ParagraphOnePenaltyTiers.expected ⟨.established, .negated⟩ = (.established, .negated) ∧
    art185_1ParagraphOnePenaltyTiers.expected ⟨.established, .established⟩ = (.negated, .established) ∧
    art185_1ParagraphOnePenaltyTiers.expected ⟨.negated, .established⟩ = (.negated, .negated) ∧
    art185_1ParagraphOnePenaltyTiers.expected ⟨.negated, .undetermined⟩ = (.negated, .negated) ∧
    art185_1ParagraphOnePenaltyTiers.expected ⟨.established, .undetermined⟩ = (.undetermined, .undetermined) ∧
    art185_1ParagraphOnePenaltyTiers.expected ⟨.undetermined, .negated⟩ = (.undetermined, .negated) := by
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
  /-- 拟判处的责任人员罚金数额（分）。 -/
  fineFen : Nat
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
     assumptions := ["金额以整数分输入，1 元等于 100 分。"]
     externalFacts := ["拟判处的责任人员罚金数额（分）。"] },
   fun f => FactStatus.ofBool (decide (3_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 30_000_000))⟩

theorem art185_1_basic_fine_bounds_iff (f : EntrustedPropertyFineFacts) :
    art185_1BasicFineBounds.expected f = .established ↔
      3_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 30_000_000 := by
  unfold art185_1BasicFineBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art185_1_basic_fine_bounds_negated_iff (f : EntrustedPropertyFineFacts) :
    art185_1BasicFineBounds.expected f = .negated ↔
      f.fineFen < 3_000_000 ∨ 30_000_000 < f.fineFen := by
  unfold art185_1BasicFineBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art185_1_basic_fine_bounds_edges :
    art185_1BasicFineBounds.expected ⟨2_999_999⟩ = .negated ∧
    art185_1BasicFineBounds.expected ⟨3_000_000⟩ = .established ∧
    art185_1BasicFineBounds.expected ⟨30_000_000⟩ = .established ∧
    art185_1BasicFineBounds.expected ⟨30_000_001⟩ = .negated := by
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
     assumptions := ["金额以整数分输入，1 元等于 100 分。"]
     externalFacts := ["拟判处的责任人员罚金数额（分）。"] },
   fun f => FactStatus.ofBool (decide (5_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 50_000_000))⟩

theorem art185_1_aggravated_fine_bounds_iff (f : EntrustedPropertyFineFacts) :
    art185_1AggravatedFineBounds.expected f = .established ↔
      5_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 50_000_000 := by
  unfold art185_1AggravatedFineBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art185_1_aggravated_fine_bounds_negated_iff (f : EntrustedPropertyFineFacts) :
    art185_1AggravatedFineBounds.expected f = .negated ↔
      f.fineFen < 5_000_000 ∨ 50_000_000 < f.fineFen := by
  unfold art185_1AggravatedFineBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art185_1_aggravated_fine_bounds_edges :
    art185_1AggravatedFineBounds.expected ⟨4_999_999⟩ = .negated ∧
    art185_1AggravatedFineBounds.expected ⟨5_000_000⟩ = .established ∧
    art185_1AggravatedFineBounds.expected ⟨50_000_000⟩ = .established ∧
    art185_1AggravatedFineBounds.expected ⟨50_000_001⟩ = .negated := by
  decide

/-! ## 五、第185条之一第二款：公众资金管理机构等违反国家规定运用资金 -/

@[legal_model] structure PublicFundsInstitutionFacts where
  /-- 社会保障基金管理机构、住房公积金管理机构等公众资金管理机构，以及保险公司、保险资产管理公司、证券投资基金管理公司。 -/
  isListedPublicFundsInstitution : FactStatus
  /-- 违反国家规定运用资金。 -/
  violatesStateRegulationsOnFundUse : FactStatus
  /-- 情节至少达到严重程度，含特别严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art185_1ParagraphTwoElements :
    LegalModel (PublicFundsInstitutionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 185 1) "2"
       "社会保障基金管理机构、住房公积金管理机构等公众资金管理机构，以及保险公司、保险资产管理公司、证券投资基金管理公司，违反国家规定运用资金的，对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 185 1) "1"
         "情节严重的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员",
         .relatedProvision,
         "第二款仅就责任人员转引第一款，第一款的单位罚金不随之转入。"⟩]
     methods := [.literal, .systematic]
     conclusion := "按本模型所采解释，第二款所列机构违反国家规定运用资金且情节达到严重程度，三个要件才全部成立。任一要件被否定则不成立。"
     scopeNote := "第二款实行单罚制，仅对直接负责的主管人员和其他直接责任人员依第一款分档处罚，不对单位判处罚金。"
     assumptions := ["第二款没有重复写明情节严重。本模型将转引理解为一并适用第一款的情节门槛，保留法学复核。"]
     externalFacts := ["机构属性、资金运用是否违反国家规定、情节是否达到严重程度，均由外部核定。"] },
   fun f =>
     (f.isListedPublicFundsInstitution.and f.violatesStateRegulationsOnFundUse).and
       f.seriousCircumstances⟩

theorem art185_1_paragraph_two_elements_iff (f : PublicFundsInstitutionFacts) :
    art185_1ParagraphTwoElements.expected f = .established ↔
      f.isListedPublicFundsInstitution = .established ∧
        f.violatesStateRegulationsOnFundUse = .established ∧
        f.seriousCircumstances = .established := by
  unfold art185_1ParagraphTwoElements
  simp only [FactStatus.and_eq_established_iff, and_assoc]

theorem art185_1_paragraph_two_elements_negated_iff (f : PublicFundsInstitutionFacts) :
    art185_1ParagraphTwoElements.expected f = .negated ↔
      f.isListedPublicFundsInstitution = .negated ∨
        f.violatesStateRegulationsOnFundUse = .negated ∨
        f.seriousCircumstances = .negated := by
  unfold art185_1ParagraphTwoElements
  simp only [FactStatus.and_eq_negated_iff, or_assoc]

theorem art185_1_paragraph_two_elements_edges :
    art185_1ParagraphTwoElements.expected ⟨.established, .established, .established⟩ = .established ∧
    art185_1ParagraphTwoElements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art185_1ParagraphTwoElements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art185_1ParagraphTwoElements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art185_1ParagraphTwoElements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art185_1ParagraphTwoElements.expected ⟨.established, .established, .undetermined⟩ = .undetermined ∧
    art185_1ParagraphTwoElements.expected ⟨.undetermined, .established, .negated⟩ = .negated := by
  decide

-- 第二款要件的输出直接交给第一款的责任人员分档规则。
example :
    let tiers := fun serious special =>
      art185_1ParagraphOnePenaltyTiers.expected
        ⟨art185_1ParagraphTwoElements.expected ⟨.established, .established, serious⟩, special⟩
    tiers .negated .established = (.negated, .negated) ∧
    tiers .undetermined .established = (.negated, .undetermined) ∧
    tiers .established .negated = (.established, .negated) ∧
    tiers .established .established = (.negated, .established) := by decide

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
example : art185_1ParagraphTwoElements.supporting.map
    (fun s => (s.provision.article, s.provision.paragraph)) =
      [((.inserted 185 1 : ArticleId), "1")] := rfl
example : art185_1BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art185_1AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art185_1BasicFineBounds.supporting.map
    (fun s => s.provision.article.base) = [99] := rfl
example : art185_1AggravatedFineBounds.supporting.map
    (fun s => s.provision.article.base) = [99] := rfl

end CnLaw.Semantics.CriminalEntrustedPropertyMisappropriation
