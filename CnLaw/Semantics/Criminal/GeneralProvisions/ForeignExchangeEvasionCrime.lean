import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百九十条：逃汇罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三章第四节
破坏金融管理秩序罪：
第一百九十条：公司、企业或者其他单位，违反国家规定，擅自将外汇存放境外，或者将境内的
外汇非法转移到境外，数额较大的，对单位判处逃汇数额百分之五以上百分之三十以下罚金，并对其
直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑或者拘役；数额巨大或者有其他严重
情节的，对单位判处逃汇数额百分之五以上百分之三十以下罚金，并对其直接负责的主管人员和其他
直接责任人员，处五年以上有期徒刑。

本模块核验第190条：构成要件（公司、企业或者其他单位 ∧ 违反国家规定 ∧ （擅自将外汇存放境外
∨ 将境内的外汇非法转移到境外） ∧ 数额较大）、两档法定刑（基本档与数额巨大或者有其他严重
情节的加重档）、责任人员两档有期徒刑幅度（基本档 6–60 个月、加重档 60–180 个月，第45条、
第99条）、对单位判处的罚金按逃汇数额百分之五以上百分之三十以下（以整数分交叉相乘不等式
精确核验，两档同此幅度）。

本模块不认定立法缺陷。“公司、企业或者其他单位”“违反国家规定”“擅自将外汇存放境外”
“将境内的外汇非法转移到境外”“数额较大”“数额巨大”“有其他严重情节”“逃汇数额”
“直接负责的主管人员和其他直接责任人员”的认定（含具体数额标准），拘役、罚金数额的裁量、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalForeignExchangeEvasion

open CnLaw CnLaw.Organization

/-! ## 一、第190条：逃汇罪的构成要件 -/

@[legal_model] structure Art190ElementsFacts where
  /-- 公司、企业或者其他单位。 -/
  qualifyingUnit : FactStatus
  /-- 违反国家规定。 -/
  violatesStateRegulations : FactStatus
  /-- 擅自将外汇存放境外。 -/
  depositsFxAbroadWithoutAuthorization : FactStatus
  /-- 将境内的外汇非法转移到境外。 -/
  illegallyTransfersDomesticFxAbroad : FactStatus
  /-- 数额较大。 -/
  amountRelativelyLarge : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art190Elements :
    LegalModel (Art190ElementsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 190 "1"
       "公司、企业或者其他单位，违反国家规定，擅自将外汇存放境外，或者将境内的外汇非法转移到境外，数额较大的"
     methods := [.literal]
     conclusion := "公司、企业或者其他单位，违反国家规定，擅自将外汇存放境外，或者将境内的外汇非法转移到境外，数额较大的，第190条逃汇罪构成要件成立；单位主体、违反国家规定、两种逃汇行为之一或数额较大任一要件不成立的不成立。"
     scopeNote := "只核第190条构成要件：公司、企业或者其他单位 ∧ 违反国家规定 ∧ （擅自将外汇存放境外 ∨ 将境内的外汇非法转移到境外） ∧ 数额较大；“公司、企业或者其他单位”“违反国家规定”“擅自将外汇存放境外”“将境内的外汇非法转移到境外”“数额较大”的认定（含具体数额标准）由外部事实或有权解释核定。"
     externalFacts := ["是否为公司、企业或者其他单位，是否违反国家规定，是否擅自将外汇存放境外，是否将境内的外汇非法转移到境外，是否数额较大。"] },
   fun f => f.qualifyingUnit.and
     (f.violatesStateRegulations.and
       ((f.depositsFxAbroadWithoutAuthorization.or
         f.illegallyTransfersDomesticFxAbroad).and f.amountRelativelyLarge))⟩

theorem art190_elements_iff (f : Art190ElementsFacts) :
    art190Elements.expected f = .established ↔
      f.qualifyingUnit = .established ∧ f.violatesStateRegulations = .established ∧
        (f.depositsFxAbroadWithoutAuthorization = .established ∨
          f.illegallyTransfersDomesticFxAbroad = .established) ∧
          f.amountRelativelyLarge = .established := by
  unfold art190Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff] <;> grind

theorem art190_elements_negated_iff (f : Art190ElementsFacts) :
    art190Elements.expected f = .negated ↔
      f.qualifyingUnit = .negated ∨ f.violatesStateRegulations = .negated ∨
        (f.depositsFxAbroadWithoutAuthorization = .negated ∧
          f.illegallyTransfersDomesticFxAbroad = .negated) ∨
          f.amountRelativelyLarge = .negated := by
  unfold art190Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff] <;> grind

theorem art190_elements_edges :
    art190Elements.expected ⟨.established, .established, .negated, .established, .established⟩ =
        .established ∧
    art190Elements.expected ⟨.established, .established, .established, .negated, .established⟩ =
        .established ∧
    art190Elements.expected ⟨.negated, .established, .established, .established, .established⟩ =
        .negated ∧
    art190Elements.expected ⟨.established, .negated, .established, .established, .established⟩ =
        .negated ∧
    art190Elements.expected ⟨.established, .established, .negated, .negated, .established⟩ =
        .negated ∧
    art190Elements.expected ⟨.established, .established, .established, .established, .negated⟩ =
        .negated ∧
    art190Elements.expected ⟨.undetermined, .established, .established, .established, .established⟩ =
        .undetermined ∧
    art190Elements.expected ⟨.established, .established, .undetermined, .negated, .established⟩ =
        .undetermined ∧
    art190Elements.expected ⟨.established, .established, .established, .negated, .undetermined⟩ =
        .undetermined := by
  decide

/-! ## 二、第190条两档法定刑：基本档与数额巨大或者有其他严重情节加重档 -/

@[legal_model] structure Art190PenaltyFacts where
  /-- 第190条基本构成要件成立（含数额较大）。 -/
  elementsEstablished : FactStatus
  /-- 数额巨大。 -/
  amountHuge : FactStatus
  /-- 有其他严重情节。 -/
  otherSeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第190条两档法定刑分量：第一分量为“对单位判处逃汇数额百分之五以上百分之三十以下罚金，
并对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑或者拘役”基本档，第二分量为
“数额巨大或者有其他严重情节的，对单位判处逃汇数额百分之五以上百分之三十以下罚金，并对其
直接负责的主管人员和其他直接责任人员，处五年以上有期徒刑”加重档。加重档情节成立时优先
适用加重档，两档互斥。 -/
@[legal_model] def art190PenaltyTiers :
    LegalModel (Art190PenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 190 "1"
       "公司、企业或者其他单位，违反国家规定，擅自将外汇存放境外，或者将境内的外汇非法转移到境外，数额较大的，对单位判处逃汇数额百分之五以上百分之三十以下罚金，并对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑或者拘役；数额巨大或者有其他严重情节的，对单位判处逃汇数额百分之五以上百分之三十以下罚金，并对其直接负责的主管人员和其他直接责任人员，处五年以上有期徒刑。"
     methods := [.literal, .systematic]
     conclusion := "第190条基本构成要件成立且数额巨大、有其他严重情节均为否定 → 基本档（对单位判处逃汇数额百分之五以上百分之三十以下罚金，并对直接负责的主管人员和其他直接责任人员处五年以下有期徒刑或者拘役）；构成要件成立且数额巨大或者有其他严重情节 → 加重档（对单位判处逃汇数额百分之五以上百分之三十以下罚金，并对责任人员处五年以上有期徒刑）；两档互斥。"
     scopeNote := "只核第190条两档法定刑选择：数额巨大或者有其他严重情节成立进入加重档，否定且基本构成要件成立为基本档；罚金具体适用与宣告刑裁量不在本模型。"
     externalFacts := ["第190条基本构成要件是否成立，数额是否巨大，是否有其他严重情节。"] },
   fun f =>
     (f.elementsEstablished.and (f.amountHuge.or f.otherSeriousCircumstances).not,
      f.elementsEstablished.and (f.amountHuge.or f.otherSeriousCircumstances))⟩

theorem art190_penalty_tiers_iff (f : Art190PenaltyFacts) :
    ((art190PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.amountHuge = .negated ∧
        f.otherSeriousCircumstances = .negated) ∧
    ((art190PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧
        (f.amountHuge = .established ∨ f.otherSeriousCircumstances = .established)) := by
  unfold art190PenaltyTiers
  cases f with
  | mk e h o => cases e <;> cases h <;> cases o <;> decide

theorem art190_penalty_tiers_negated_iff (f : Art190PenaltyFacts) :
    ((art190PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.amountHuge = .established ∨
        f.otherSeriousCircumstances = .established) ∧
    ((art190PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨
        (f.amountHuge = .negated ∧ f.otherSeriousCircumstances = .negated)) := by
  unfold art190PenaltyTiers
  cases f with
  | mk e h o => cases e <;> cases h <;> cases o <;> decide

theorem art190_penalty_tiers_exclusive (f : Art190PenaltyFacts) :
    ¬ ((art190PenaltyTiers.expected f).1 = .established ∧
        (art190PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e h o => cases e <;> cases h <;> cases o <;> decide

theorem art190_penalty_tiers_edges :
    (art190PenaltyTiers.expected ⟨.established, .negated, .negated⟩).1 = .established ∧
    (art190PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2 = .negated ∧
    (art190PenaltyTiers.expected ⟨.established, .established, .negated⟩).1 = .negated ∧
    (art190PenaltyTiers.expected ⟨.established, .established, .negated⟩).2 = .established ∧
    (art190PenaltyTiers.expected ⟨.established, .negated, .established⟩).1 = .negated ∧
    (art190PenaltyTiers.expected ⟨.established, .negated, .established⟩).2 = .established ∧
    (art190PenaltyTiers.expected ⟨.established, .established, .established⟩).1 = .negated ∧
    (art190PenaltyTiers.expected ⟨.established, .established, .established⟩).2 = .established ∧
    (art190PenaltyTiers.expected ⟨.negated, .established, .established⟩).1 = .negated ∧
    (art190PenaltyTiers.expected ⟨.negated, .established, .established⟩).2 = .negated ∧
    (art190PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).1 = .undetermined ∧
    (art190PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2 = .undetermined := by
  decide

/-! ## 三、第190条责任人员两档有期徒刑幅度：基本档 6–60 月、加重档 60–180 月（第45条、第99条） -/

@[legal_model] structure Art190FixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art190BasicResponsibleFixedTermBounds :
    LegalModel (Art190FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 190 "1"
       "并对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第190条基本档“五年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第190条基本档对直接负责的主管人员和其他直接责任人员“处五年以下有期徒刑或者拘役”的有期徒刑部分月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第190条基本档责任人员有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役与宣告刑裁量不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art190_basic_responsible_fixed_term_bounds_iff (f : Art190FixedTermFacts) :
    art190BasicResponsibleFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art190BasicResponsibleFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art190_basic_responsible_fixed_term_bounds_negated_iff (f : Art190FixedTermFacts) :
    art190BasicResponsibleFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art190BasicResponsibleFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art190_basic_responsible_fixed_term_bounds_edges :
    art190BasicResponsibleFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art190BasicResponsibleFixedTermBounds.expected ⟨6⟩ = .established ∧
    art190BasicResponsibleFixedTermBounds.expected ⟨60⟩ = .established ∧
    art190BasicResponsibleFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art190AggravatedResponsibleFixedTermBounds :
    LegalModel (Art190FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 190 "1"
       "并对其直接负责的主管人员和其他直接责任人员，处五年以上有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第190条加重档“五年以上有期徒刑”的单一有期徒刑上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故五年以上有期徒刑部分以60个月为下限且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第190条加重档对直接负责的主管人员和其他直接责任人员“处五年以上有期徒刑”的有期徒刑部分月数须在 60 至 180 个月之间（含本数，第45条十五年上限）；罚金、减轻处罚及数罪并罚不在本模型。"
     scopeNote := "只核第190条加重档责任人员有期徒刑部分的闭区间（60个月下限、第45条十五年上限180个月）；罚金、减轻处罚及数罪并罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art190_aggravated_responsible_fixed_term_bounds_iff (f : Art190FixedTermFacts) :
    art190AggravatedResponsibleFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art190AggravatedResponsibleFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art190_aggravated_responsible_fixed_term_bounds_negated_iff
    (f : Art190FixedTermFacts) :
    art190AggravatedResponsibleFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 180 < f.sentencedMonths := by
  unfold art190AggravatedResponsibleFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art190_aggravated_responsible_fixed_term_bounds_edges :
    art190AggravatedResponsibleFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art190AggravatedResponsibleFixedTermBounds.expected ⟨60⟩ = .established ∧
    art190AggravatedResponsibleFixedTermBounds.expected ⟨180⟩ = .established ∧
    art190AggravatedResponsibleFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 四、第190条对单位判处的罚金：逃汇数额百分之五以上百分之三十以下（两档同此幅度） -/

@[legal_model] structure Art190FineFacts where
  /-- 逃汇数额（单位：分，1元=100分）。 -/
  fxAmountFen : Nat
  /-- 对单位判处的罚金（单位：分，1元=100分）。 -/
  fineFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art190UnitFineRange :
    LegalModel (Art190FineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 190 "1"
       "对单位判处逃汇数额百分之五以上百分之三十以下罚金"
     methods := [.literal]
     conclusion := "第190条对单位判处的罚金须在逃汇数额的百分之五以上百分之三十以下：逃汇数额 ≤ 20 × 罚金 ∧ 10 × 罚金 ≤ 3 × 逃汇数额（含本数，以整数分交叉相乘精确表示）；逃汇数额为 0 分时仅罚金 0 分成立；两档适用同一幅度。"
     scopeNote := "只核第190条对单位判处的罚金与逃汇数额的百分比区间（第99条“以上”“以下”包括本数）；逃汇数额计算口径、罚金裁量与宣告刑裁量不在本模型。"
     assumptions := ["逃汇数额与罚金均以整数分表示，1元=100分；百分比关系以交叉相乘整数不等式核验，无浮点近似。"]
     externalFacts := ["逃汇数额（分），对单位判处的罚金金额（分）。"] },
   fun f => FactStatus.ofBool (decide (f.fxAmountFen ≤ 20 * f.fineFen ∧
     10 * f.fineFen ≤ 3 * f.fxAmountFen))⟩

theorem art190_unit_fine_range_iff (f : Art190FineFacts) :
    art190UnitFineRange.expected f = .established ↔
      f.fxAmountFen ≤ 20 * f.fineFen ∧ 10 * f.fineFen ≤ 3 * f.fxAmountFen := by
  unfold art190UnitFineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art190_unit_fine_range_negated_iff (f : Art190FineFacts) :
    art190UnitFineRange.expected f = .negated ↔
      20 * f.fineFen < f.fxAmountFen ∨ 3 * f.fxAmountFen < 10 * f.fineFen := by
  unfold art190UnitFineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art190_unit_fine_range_edges :
    art190UnitFineRange.expected ⟨100_000, 4_999⟩ = .negated ∧
    art190UnitFineRange.expected ⟨100_000, 5_000⟩ = .established ∧
    art190UnitFineRange.expected ⟨100_000, 30_000⟩ = .established ∧
    art190UnitFineRange.expected ⟨100_000, 30_001⟩ = .negated ∧
    art190UnitFineRange.expected ⟨0, 0⟩ = .established ∧
    art190UnitFineRange.expected ⟨0, 1⟩ = .negated ∧
    art190UnitFineRange.expected ⟨4, 1⟩ = .established ∧
    art190UnitFineRange.expected ⟨3, 1⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art190Elements.reading.source.provision.article.base,
        art190Elements.reading.source.provision.paragraph),
      (art190PenaltyTiers.reading.source.provision.article.base,
        art190PenaltyTiers.reading.source.provision.paragraph),
      (art190BasicResponsibleFixedTermBounds.reading.source.provision.article.base,
        art190BasicResponsibleFixedTermBounds.reading.source.provision.paragraph),
      (art190AggravatedResponsibleFixedTermBounds.reading.source.provision.article.base,
        art190AggravatedResponsibleFixedTermBounds.reading.source.provision.paragraph),
      (art190UnitFineRange.reading.source.provision.article.base,
        art190UnitFineRange.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(190, "1"), (190, "1"), (190, "1"), (190, "1"), (190, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art190BasicResponsibleFixedTermBounds.supporting.map
      (fun s => s.provision.article.base) = [45, 99] := rfl
example :
    art190AggravatedResponsibleFixedTermBounds.supporting.map
      (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalForeignExchangeEvasion
