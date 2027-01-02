import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百六十条：欺诈发行证券罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第一百六十条：

第一款：在招股说明书、认股书、公司、企业债券募集办法等发行文件中隐瞒重要事实或者编造重大虚假内容，发行股票或者公司、企业债券、存托凭证或者国务院依法认定的其他证券，数额巨大、后果严重或者有其他严重情节的，处五年以下有期徒刑或者拘役，并处或者单处罚金；数额特别巨大、后果特别严重或者有其他特别严重情节的，处五年以上有期徒刑，并处罚金。

第二款：控股股东、实际控制人组织、指使实施前款行为的，处五年以下有期徒刑或者拘役，并处或者单处非法募集资金金额百分之二十以上一倍以下罚金；数额特别巨大、后果特别严重或者有其他特别严重情节的，处五年以上有期徒刑，并处非法募集资金金额百分之二十以上一倍以下罚金。

第三款：单位犯前两款罪的，对单位判处非法募集资金金额百分之二十以上一倍以下罚金，并对其直接负责的主管人员和其他直接责任人员，依照第一款的规定处罚。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度 → 罚金比例幅度」核验第160条：
第一款构成要件为“在发行文件中隐瞒重要事实或者编造重大虚假内容 ∧ 发行股票、公司、企业债券、存托凭证或者国务院依法认定的其他证券 ∧ （数额巨大、后果严重或者有其他严重情节）”；
法定刑分基本档与特别严重档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月；五年以上有期徒刑依第45条上限十五年 = 60 至 180 个月）。拘役、罚金不在本模型的量刑幅度之列；
第二款罚金幅度为“非法募集资金金额百分之二十以上一倍以下”，即 100 × 罚金 ≥ 20 × 募集资金金额 ∧ 100 × 罚金 ≤ 100 × 募集资金金额（以分为单位）。
第二款控股股东、实际控制人组织、指使实施与第三款单位犯罪不在本模型。

本模块不认定立法缺陷。“招股说明书、认股书、公司、企业债券募集办法等发行文件”“隐瞒重要事实或者编造重大虚假内容”
“数额巨大、后果严重或者有其他严重情节”“特别巨大、特别严重或者特别严重情节”的认定、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalFraudulentSecuritiesIssuance

open CnLaw CnLaw.Organization

/-! ## 一、第160条第一款：欺诈发行证券罪的构成要件 -/

@[legal_model] structure FraudulentSecuritiesIssuanceFacts where
  /-- 在招股说明书、认股书、公司、企业债券募集办法等发行文件中隐瞒重要事实或者编造重大虚假内容。 -/
  usesFraudulentIssuanceDocuments : FactStatus
  /-- 发行股票或者公司、企业债券、存托凭证或者国务院依法认定的其他证券（聚合条文明列的证券类别）。 -/
  issuesSecurities : FactStatus
  /-- 数额巨大、后果严重或者有其他严重情节（聚合条文明列的情形）。 -/
  amountHugeOrSeriousConsequences : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art160Elements :
    LegalModel (FraudulentSecuritiesIssuanceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 160 "1"
       "在招股说明书、认股书、公司、企业债券募集办法等发行文件中隐瞒重要事实或者编造重大虚假内容，发行股票或者公司、企业债券、存托凭证或者国务院依法认定的其他证券，数额巨大、后果严重或者有其他严重情节的，处五年以下有期徒刑或者拘役，并处或者单处罚金；数额特别巨大、后果特别严重或者有其他特别严重情节的，处五年以上有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "在发行文件中隐瞒重要事实或者编造重大虚假内容 ∧ 发行股票、公司、企业债券、存托凭证或者国务院依法认定的其他证券 ∧ （数额巨大、后果严重或者有其他严重情节）的，第160条第一款欺诈发行证券罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第160条第一款的构成要件：“发行文件”“隐瞒重要事实或者编造重大虚假内容”“证券类别”“数额巨大、后果严重或者有其他严重情节”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在发行文件中隐瞒重要事实或者编造重大虚假内容，是否发行相应证券，是否数额巨大、后果严重或者有其他严重情节。"] },
   fun f =>
     (f.usesFraudulentIssuanceDocuments.and f.issuesSecurities).and
       f.amountHugeOrSeriousConsequences⟩

theorem art160_elements_iff (f : FraudulentSecuritiesIssuanceFacts) :
    art160Elements.expected f = .established ↔
      (f.usesFraudulentIssuanceDocuments = .established ∧
        f.issuesSecurities = .established ∧
        f.amountHugeOrSeriousConsequences = .established) := by
  unfold art160Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art160_elements_negated_iff (f : FraudulentSecuritiesIssuanceFacts) :
    art160Elements.expected f = .negated ↔
      (f.usesFraudulentIssuanceDocuments = .negated ∨
        f.issuesSecurities = .negated ∨
        f.amountHugeOrSeriousConsequences = .negated) := by
  unfold art160Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art160_elements_edges :
    art160Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art160Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art160Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art160Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art160Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art160Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第160条第一款两档法定刑：基本档与特别严重档 -/

@[legal_model] structure FraudulentSecuritiesIssuancePenaltyFacts where
  /-- 第160条第一款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 数额特别巨大、后果特别严重或者有其他特别严重情节。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第160条第一款两档法定刑分量：第一分量为“五年以下有期徒刑或者拘役，并处或者单处罚金”基本档，
第二分量为“数额特别巨大、后果特别严重或者有其他特别严重情节的，处五年以上有期徒刑，并处罚金”加重档。 -/
@[legal_model] def art160PenaltyTiers :
    LegalModel (FraudulentSecuritiesIssuancePenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 160 "1"
       "数额特别巨大、后果特别严重或者有其他特别严重情节的，处五年以上有期徒刑，并处罚金。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 160 "1"
         "处五年以下有期徒刑或者拘役，并处或者单处罚金",
         .relatedProvision,
         "第160条第一款前半句规定基本档五年以下有期徒刑或者拘役；后半句规定特别严重情节档，处五年以上有期徒刑，并处罚金。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且未达特别严重情节的，处五年以下有期徒刑或者拘役，并处或者单处罚金；构成要件成立且特别严重情节的，处五年以上有期徒刑，并处罚金。"
     scopeNote := "只核第160条第一款基本档与特别严重档的选择；“特别严重情节”的认定与宣告刑裁量由外部核定；拘役、罚金不在本模型的量刑幅度之列。"
     externalFacts := ["第160条第一款构成要件是否成立，是否数额特别巨大、后果特别严重或者有其他特别严重情节。"] },
   fun f =>
     (f.elementsEstablished.and f.especiallySeriousCircumstances.not,
      f.elementsEstablished.and f.especiallySeriousCircumstances)⟩

theorem art160_penalty_tiers_iff (f : FraudulentSecuritiesIssuancePenaltyFacts) :
    ((art160PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .negated) ∧
    ((art160PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .established) := by
  unfold art160PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art160_penalty_tiers_negated_iff (f : FraudulentSecuritiesIssuancePenaltyFacts) :
    ((art160PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .established) ∧
    ((art160PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .negated) := by
  unfold art160PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art160_penalty_tiers_exclusive (f : FraudulentSecuritiesIssuancePenaltyFacts) :
    ¬ ((art160PenaltyTiers.expected f).1 = .established ∧
        (art160PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art160_penalty_tiers_edges :
    (art160PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art160PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art160PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art160PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art160PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art160PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art160PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art160PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第160条有期徒刑幅度：基本档 6–60 月、加重档 60–180 月（第45条、第99条） -/

@[legal_model] structure FraudulentSecuritiesIssuanceFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art160BasicFixedTermBounds :
    LegalModel (FraudulentSecuritiesIssuanceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 160 "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第160条第一款基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第160条第一款基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役、罚金不在本模型的量刑幅度之列。"
     scopeNote := "只核第160条第一款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、罚金不在本模型的量刑幅度之列。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art160_basic_fixed_term_bounds_iff (f : FraudulentSecuritiesIssuanceFixedTermFacts) :
    art160BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art160BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art160_basic_fixed_term_bounds_negated_iff
    (f : FraudulentSecuritiesIssuanceFixedTermFacts) :
    art160BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art160BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art160_basic_fixed_term_bounds_edges :
    art160BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art160BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art160BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art160BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art160AggravatedFixedTermBounds :
    LegalModel (FraudulentSecuritiesIssuanceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 160 "1"
       "处五年以上有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本条加重档“五年以上有期徒刑”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故五年以上有期徒刑的下界为60个月且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第160条第一款加重档“五年以上有期徒刑”的宣告刑月数须在 60 至 180 个月之间（含本数，上限依第45条十五年）；罚金不在本模型的量刑幅度之列。"
     scopeNote := "只核第160条第一款加重档有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）；罚金不在本模型的量刑幅度之列。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12))⟩

theorem art160_aggravated_fixed_term_bounds_iff (f : FraudulentSecuritiesIssuanceFixedTermFacts) :
    art160AggravatedFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12 := by
  unfold art160AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art160_aggravated_fixed_term_bounds_negated_iff
    (f : FraudulentSecuritiesIssuanceFixedTermFacts) :
    art160AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 15 * 12 < f.sentencedMonths := by
  unfold art160AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art160_aggravated_fixed_term_bounds_edges :
    art160AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art160AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art160AggravatedFixedTermBounds.expected ⟨15 * 12⟩ = .established ∧
    art160AggravatedFixedTermBounds.expected ⟨15 * 12 + 1⟩ = .negated := by
  decide

/-! ## 四、第160条第二款罚金比例幅度：非法募集资金金额百分之二十以上一倍以下 -/

@[legal_model] structure FraudulentSecuritiesIssuanceFineFacts where
  /-- 非法募集资金金额（分，1 元 = 100 分）。 -/
  raisedAmountFen : Nat
  /-- 拟判处的罚金数额（分）。 -/
  fineFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art160FineRatioBounds :
    LegalModel (FraudulentSecuritiesIssuanceFineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 160 "2"
       "并处或者单处非法募集资金金额百分之二十以上一倍以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故罚金比例为包含 20% 与 100%（一倍）的闭区间。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第160条第二款罚金数额须满足：100 × 罚金 ≥ 20 × 非法募集资金金额 ∧ 100 × 罚金 ≤ 100 × 非法募集资金金额（即 20% 至 100%（一倍），含两端，以分为单位）。"
     scopeNote := "只核第160条第二款罚金占非法募集资金金额 20% 至 100%（一倍）的闭区间比例约束（第99条以上以下包括本数）；第二款控股股东、实际控制人组织、指使实施与第三款单位犯罪不在本模型。"
     assumptions := ["金额以分表示（1 元 = 100 分）。"]
     externalFacts := ["非法募集资金金额（分），拟判处的罚金数额（分）。"] },
   fun f =>
     FactStatus.ofBool (decide (20 * f.raisedAmountFen ≤ 100 * f.fineFen ∧
       100 * f.fineFen ≤ 100 * f.raisedAmountFen))⟩

theorem art160_fine_ratio_bounds_iff (f : FraudulentSecuritiesIssuanceFineFacts) :
    art160FineRatioBounds.expected f = .established ↔
      20 * f.raisedAmountFen ≤ 100 * f.fineFen ∧
        100 * f.fineFen ≤ 100 * f.raisedAmountFen := by
  unfold art160FineRatioBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art160_fine_ratio_bounds_negated_iff (f : FraudulentSecuritiesIssuanceFineFacts) :
    art160FineRatioBounds.expected f = .negated ↔
      100 * f.fineFen < 20 * f.raisedAmountFen ∨
        100 * f.raisedAmountFen < 100 * f.fineFen := by
  unfold art160FineRatioBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art160_fine_ratio_bounds_edges :
    art160FineRatioBounds.expected ⟨10_000_000, 1_999_999⟩ = .negated ∧
    art160FineRatioBounds.expected ⟨10_000_000, 2_000_000⟩ = .established ∧
    art160FineRatioBounds.expected ⟨10_000_000, 10_000_000⟩ = .established ∧
    art160FineRatioBounds.expected ⟨10_000_000, 10_000_001⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art160Elements.reading.source.provision.article.base,
        art160Elements.reading.source.provision.paragraph),
      (art160PenaltyTiers.reading.source.provision.article.base,
        art160PenaltyTiers.reading.source.provision.paragraph),
      (art160BasicFixedTermBounds.reading.source.provision.article.base,
        art160BasicFixedTermBounds.reading.source.provision.paragraph),
      (art160AggravatedFixedTermBounds.reading.source.provision.article.base,
        art160AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art160FineRatioBounds.reading.source.provision.article.base,
        art160FineRatioBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(160, "1"), (160, "1"), (160, "1"), (160, "1"), (160, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art160BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art160AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art160FineRatioBounds.supporting.map
    (fun s => s.provision.article.base) = [99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条第一款基本档）。
example : art160PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [160] := rfl

end CnLaw.Semantics.CriminalFraudulentSecuritiesIssuance
