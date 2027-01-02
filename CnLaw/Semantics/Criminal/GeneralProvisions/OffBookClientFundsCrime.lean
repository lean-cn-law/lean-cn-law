import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百八十七条：吸收客户资金不入帐罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第一百八十七条：

第一款：银行或者其他金融机构的工作人员吸收客户资金不入帐，数额巨大或者造成重大损失的，处五年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金；数额特别巨大或者造成特别重大损失的，处五年以上有期徒刑，并处五万元以上五十万元以下罚金。

第二款：单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度 → 罚金幅度」核验第187条：
构成要件为“银行或者其他金融机构的工作人员 ∧ 吸收客户资金不入帐 ∧ （数额巨大或者造成重大损失）”；
法定刑分基本档与特别严重档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月；五年以上有期徒刑依第45条上限十五年 = 60 至 180 个月）。拘役不在本模型；
基本档罚金为二万元以上二十万元以下（2,000,000–20,000,000 分）；特别严重档罚金为五万元以上五十万元以下（5,000,000–50,000,000 分），以分为单位。
第二款单位犯罪不在本模型。

本模块不认定立法缺陷。“银行或者其他金融机构的工作人员”“吸收客户资金不入帐”“数额巨大、造成重大损失”“特别巨大、特别重大损失”
的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalOffBookClientFunds

open CnLaw CnLaw.Organization

/-! ## 一、第187条第一款：吸收客户资金不入帐罪的构成要件 -/

@[legal_model] structure OffBookClientFundsFacts where
  /-- 银行或者其他金融机构的工作人员。 -/
  isBankOrFinancialInstitutionEmployee : FactStatus
  /-- 吸收客户资金不入帐。 -/
  takesClientFundsOffTheBooks : FactStatus
  /-- 数额巨大或者造成重大损失（聚合条文明列的两种情形）。 -/
  amountHugeOrMajorLoss : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art187Elements :
    LegalModel (OffBookClientFundsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 187 "1"
       "银行或者其他金融机构的工作人员吸收客户资金不入帐，数额巨大或者造成重大损失的，处五年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金；数额特别巨大或者造成特别重大损失的，处五年以上有期徒刑，并处五万元以上五十万元以下罚金。"
     methods := [.literal]
     conclusion := "银行或者其他金融机构的工作人员 ∧ 吸收客户资金不入帐 ∧ （数额巨大或者造成重大损失）的，第187条第一款吸收客户资金不入帐罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第187条第一款的构成要件：“银行或者其他金融机构的工作人员”“吸收客户资金不入帐”“数额巨大或者造成重大损失”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为银行或者其他金融机构的工作人员，是否吸收客户资金不入帐，是否数额巨大或者造成重大损失。"] },
   fun f =>
     (f.isBankOrFinancialInstitutionEmployee.and f.takesClientFundsOffTheBooks).and
       f.amountHugeOrMajorLoss⟩

theorem art187_elements_iff (f : OffBookClientFundsFacts) :
    art187Elements.expected f = .established ↔
      (f.isBankOrFinancialInstitutionEmployee = .established ∧
        f.takesClientFundsOffTheBooks = .established ∧
        f.amountHugeOrMajorLoss = .established) := by
  unfold art187Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art187_elements_negated_iff (f : OffBookClientFundsFacts) :
    art187Elements.expected f = .negated ↔
      (f.isBankOrFinancialInstitutionEmployee = .negated ∨
        f.takesClientFundsOffTheBooks = .negated ∨
        f.amountHugeOrMajorLoss = .negated) := by
  unfold art187Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art187_elements_edges :
    art187Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art187Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art187Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art187Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art187Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art187Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第187条第一款两档法定刑：基本档与特别严重档 -/

@[legal_model] structure OffBookClientFundsPenaltyFacts where
  /-- 第187条第一款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 数额特别巨大或者造成特别重大损失。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第187条第一款两档法定刑分量：第一分量为“五年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金”基本档，
第二分量为“数额特别巨大或者造成特别重大损失的，处五年以上有期徒刑，并处五万元以上五十万元以下罚金”加重档。 -/
@[legal_model] def art187PenaltyTiers :
    LegalModel (OffBookClientFundsPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 187 "1"
       "数额特别巨大或者造成特别重大损失的，处五年以上有期徒刑，并处五万元以上五十万元以下罚金。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 187 "1"
         "处五年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金",
         .relatedProvision,
         "第187条第一款前半句规定基本档五年以下有期徒刑或者拘役；后半句规定特别严重情形，处五年以上有期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且未达特别严重情形的，处五年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金；构成要件成立且特别严重情形的，处五年以上有期徒刑，并处五万元以上五十万元以下罚金。"
     scopeNote := "只核第187条第一款基本档与特别严重档的选择；“特别严重情形”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第187条第一款构成要件是否成立，是否数额特别巨大或者造成特别重大损失。"] },
   fun f =>
     (f.elementsEstablished.and f.especiallySeriousCircumstances.not,
      f.elementsEstablished.and f.especiallySeriousCircumstances)⟩

theorem art187_penalty_tiers_iff (f : OffBookClientFundsPenaltyFacts) :
    ((art187PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .negated) ∧
    ((art187PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .established) := by
  unfold art187PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art187_penalty_tiers_negated_iff (f : OffBookClientFundsPenaltyFacts) :
    ((art187PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .established) ∧
    ((art187PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .negated) := by
  unfold art187PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art187_penalty_tiers_exclusive (f : OffBookClientFundsPenaltyFacts) :
    ¬ ((art187PenaltyTiers.expected f).1 = .established ∧
        (art187PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art187_penalty_tiers_edges :
    (art187PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art187PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art187PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art187PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art187PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art187PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art187PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art187PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第187条有期徒刑幅度：基本档 6–60 月、加重档 60–180 月（第45条、第99条） -/

@[legal_model] structure OffBookClientFundsFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art187BasicFixedTermBounds :
    LegalModel (OffBookClientFundsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 187 "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第187条第一款基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第187条第一款基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第187条第一款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art187_basic_fixed_term_bounds_iff (f : OffBookClientFundsFixedTermFacts) :
    art187BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art187BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art187_basic_fixed_term_bounds_negated_iff (f : OffBookClientFundsFixedTermFacts) :
    art187BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art187BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art187_basic_fixed_term_bounds_edges :
    art187BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art187BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art187BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art187BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art187AggravatedFixedTermBounds :
    LegalModel (OffBookClientFundsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 187 "1"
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
     conclusion := "第187条第一款加重档“五年以上有期徒刑”的宣告刑月数须在 60 至 180 个月之间（含本数，上限依第45条十五年）。"
     scopeNote := "只核第187条第一款加重档有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12))⟩

theorem art187_aggravated_fixed_term_bounds_iff (f : OffBookClientFundsFixedTermFacts) :
    art187AggravatedFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12 := by
  unfold art187AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art187_aggravated_fixed_term_bounds_negated_iff (f : OffBookClientFundsFixedTermFacts) :
    art187AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 15 * 12 < f.sentencedMonths := by
  unfold art187AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art187_aggravated_fixed_term_bounds_edges :
    art187AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art187AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art187AggravatedFixedTermBounds.expected ⟨15 * 12⟩ = .established ∧
    art187AggravatedFixedTermBounds.expected ⟨15 * 12 + 1⟩ = .negated := by
  decide

/-! ## 四、第187条罚金幅度：基本档 2,000,000–20,000,000 分、加重档 5,000,000–50,000,000 分 -/

@[legal_model] structure OffBookClientFundsFineFacts where
  /-- 拟判处的罚金数额（分，1 元 = 100 分）。 -/
  fineFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art187BasicFineBounds :
    LegalModel (OffBookClientFundsFineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 187 "1"
       "并处二万元以上二十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故二万元以上二十万元以下为闭区间 2,000,000 分至 20,000,000 分（1 元 = 100 分）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第187条第一款基本档罚金数额须在 2,000,000 分至 20,000,000 分之间（二万元以上二十万元以下，含本数，1 元 = 100 分）。"
     scopeNote := "只核第187条第一款基本档罚金的闭区间（第99条以上以下包括本数）。"
     assumptions := ["1 元 = 100 分。"]
     externalFacts := ["法院拟判处的罚金数额。"] },
   fun f => FactStatus.ofBool (decide (2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000))⟩

theorem art187_basic_fine_bounds_iff (f : OffBookClientFundsFineFacts) :
    art187BasicFineBounds.expected f = .established ↔
      2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000 := by
  unfold art187BasicFineBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art187_basic_fine_bounds_negated_iff (f : OffBookClientFundsFineFacts) :
    art187BasicFineBounds.expected f = .negated ↔
      f.fineFen < 2_000_000 ∨ 20_000_000 < f.fineFen := by
  unfold art187BasicFineBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art187_basic_fine_bounds_edges :
    art187BasicFineBounds.expected ⟨1_999_999⟩ = .negated ∧
    art187BasicFineBounds.expected ⟨2_000_000⟩ = .established ∧
    art187BasicFineBounds.expected ⟨20_000_000⟩ = .established ∧
    art187BasicFineBounds.expected ⟨20_000_001⟩ = .negated := by
  decide

@[legal_model] def art187AggravatedFineBounds :
    LegalModel (OffBookClientFundsFineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 187 "1"
       "并处五万元以上五十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故五万元以上五十万元以下为闭区间 5,000,000 分至 50,000,000 分（1 元 = 100 分）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第187条第一款加重档罚金数额须在 5,000,000 分至 50,000,000 分之间（五万元以上五十万元以下，含本数，1 元 = 100 分）。"
     scopeNote := "只核第187条第一款加重档罚金的闭区间（第99条以上以下包括本数）。"
     assumptions := ["1 元 = 100 分。"]
     externalFacts := ["法院拟判处的罚金数额。"] },
   fun f => FactStatus.ofBool (decide (5_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 50_000_000))⟩

theorem art187_aggravated_fine_bounds_iff (f : OffBookClientFundsFineFacts) :
    art187AggravatedFineBounds.expected f = .established ↔
      5_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 50_000_000 := by
  unfold art187AggravatedFineBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art187_aggravated_fine_bounds_negated_iff (f : OffBookClientFundsFineFacts) :
    art187AggravatedFineBounds.expected f = .negated ↔
      f.fineFen < 5_000_000 ∨ 50_000_000 < f.fineFen := by
  unfold art187AggravatedFineBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art187_aggravated_fine_bounds_edges :
    art187AggravatedFineBounds.expected ⟨4_999_999⟩ = .negated ∧
    art187AggravatedFineBounds.expected ⟨5_000_000⟩ = .established ∧
    art187AggravatedFineBounds.expected ⟨50_000_000⟩ = .established ∧
    art187AggravatedFineBounds.expected ⟨50_000_001⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art187Elements.reading.source.provision.article.base,
        art187Elements.reading.source.provision.paragraph),
      (art187PenaltyTiers.reading.source.provision.article.base,
        art187PenaltyTiers.reading.source.provision.paragraph),
      (art187BasicFixedTermBounds.reading.source.provision.article.base,
        art187BasicFixedTermBounds.reading.source.provision.paragraph),
      (art187AggravatedFixedTermBounds.reading.source.provision.article.base,
        art187AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art187BasicFineBounds.reading.source.provision.article.base,
        art187BasicFineBounds.reading.source.provision.paragraph),
      (art187AggravatedFineBounds.reading.source.provision.article.base,
        art187AggravatedFineBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(187, "1"), (187, "1"), (187, "1"), (187, "1"), (187, "1"), (187, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art187BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art187AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art187BasicFineBounds.supporting.map
    (fun s => s.provision.article.base) = [99] := rfl
example : art187AggravatedFineBounds.supporting.map
    (fun s => s.provision.article.base) = [99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条第一款基本档）。
example : art187PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [187] := rfl

end CnLaw.Semantics.CriminalOffBookClientFunds
