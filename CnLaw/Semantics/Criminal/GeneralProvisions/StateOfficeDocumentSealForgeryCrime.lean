import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百八十条：伪造、变造、买卖国家机关公文、证件、印章等罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章第二百八十条（三款）：

第一款：伪造、变造、买卖或者盗窃、抢夺、毁灭国家机关的公文、证件、印章的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金；情节严重的，处三年以上十年以下有期徒刑，并处罚金。
第二款：伪造公司、企业、事业单位、人民团体的印章的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金。
第三款：伪造、变造、买卖居民身份证、护照、社会保障卡、驾驶证等依法可以用于证明身份的证件的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第280条三款：
第1款与第3款分为基本档与情节严重档，第2款只有一档；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月；三年以上十年以下 = 36 至 120 个月；三年以上七年以下 = 36 至 84 个月）。
拘役、管制、剥夺政治权利与罚金不在本模型。

本模块不认定立法缺陷。“国家机关的公文、证件、印章”“公司、企业、事业单位、人民团体”“情节严重”
“等依法可以用于证明身份的证件”的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalStateOfficeDocumentSealForgery

open CnLaw CnLaw.Organization

/-! ## 一、第280条第1款：伪造、变造、买卖或者盗窃、抢夺、毁灭国家机关公文、证件、印章罪的构成要件 -/

@[legal_model] structure StateOfficeDocumentSealFacts where
  /-- 伪造、变造、买卖国家机关的公文、证件、印章。 -/
  forgesAltersOrTrades : FactStatus
  /-- 盗窃、抢夺国家机关的公文、证件、印章。 -/
  stealsOrSnatches : FactStatus
  /-- 毁灭国家机关的公文、证件、印章。 -/
  destroys : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art280Para1Elements :
    LegalModel (StateOfficeDocumentSealFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 280 "1"
       "伪造、变造、买卖或者盗窃、抢夺、毁灭国家机关的公文、证件、印章的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金；情节严重的，处三年以上十年以下有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "伪造、变造、买卖或者盗窃、抢夺、毁灭国家机关的公文、证件、印章的，第280条第1款伪造、变造、买卖国家机关公文、证件、印章罪的构成要件成立；三组行为均不成立的不成立。"
     scopeNote := "只核第280条第1款的构成要件：伪造、变造、买卖 ∨ 盗窃、抢夺 ∨ 毁灭三类行为之一；“国家机关的公文、证件、印章”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否实施伪造、变造、买卖或者盗窃、抢夺或者毁灭国家机关公文、证件、印章的行为。"] },
   fun f => (f.forgesAltersOrTrades.or f.stealsOrSnatches).or f.destroys⟩

theorem art280_para1_elements_iff (f : StateOfficeDocumentSealFacts) :
    art280Para1Elements.expected f = .established ↔
      (f.forgesAltersOrTrades = .established ∨ f.stealsOrSnatches = .established ∨
        f.destroys = .established) := by
  unfold art280Para1Elements
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art280_para1_elements_negated_iff (f : StateOfficeDocumentSealFacts) :
    art280Para1Elements.expected f = .negated ↔
      (f.forgesAltersOrTrades = .negated ∧ f.stealsOrSnatches = .negated ∧
        f.destroys = .negated) := by
  unfold art280Para1Elements
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art280_para1_elements_edges :
    art280Para1Elements.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art280Para1Elements.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art280Para1Elements.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art280Para1Elements.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art280Para1Elements.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined ∧
    art280Para1Elements.expected ⟨.undetermined, .established, .negated⟩ = .established := by
  decide

/-! ## 二、第280条第1款两档法定刑：基本档与情节严重档 -/

@[legal_model] structure StateOfficeDocumentSealPenaltyFacts where
  /-- 第280条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第280条第1款两档法定刑分量：第一分量为“三年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金”基本档，
第二分量为“情节严重的，处三年以上十年以下有期徒刑，并处罚金”情节严重档。 -/
@[legal_model] def art280Para1PenaltyTiers :
    LegalModel (StateOfficeDocumentSealPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 280 "1"
       "情节严重的，处三年以上十年以下有期徒刑，并处罚金。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 280 "1"
         "处三年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金",
         .relatedProvision,
         "第280条第1款前半句规定基本档三年以下有期徒刑、拘役、管制或者剥夺政治权利并处罚金；后半句规定情节严重的，处三年以上十年以下有期徒刑，并处罚金。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且不属情节严重的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金；构成要件成立且情节严重的，处三年以上十年以下有期徒刑，并处罚金。"
     scopeNote := "只核第280条第1款的基本档与情节严重档选择；“情节严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第280条第1款构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art280_para1_penalty_tiers_iff (f : StateOfficeDocumentSealPenaltyFacts) :
    ((art280Para1PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art280Para1PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art280Para1PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art280_para1_penalty_tiers_negated_iff (f : StateOfficeDocumentSealPenaltyFacts) :
    ((art280Para1PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art280Para1PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art280Para1PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art280_para1_penalty_tiers_exclusive (f : StateOfficeDocumentSealPenaltyFacts) :
    ¬ ((art280Para1PenaltyTiers.expected f).1 = .established ∧
        (art280Para1PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art280_para1_penalty_tiers_edges :
    (art280Para1PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art280Para1PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art280Para1PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art280Para1PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art280Para1PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art280Para1PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art280Para1PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art280Para1PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第280条第1款有期徒刑幅度：基本档 6–36 月、情节严重档 36–120 月（第45条、第99条） -/

@[legal_model] structure StateOfficeDocumentSealFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art280Para1BasicFixedTermBounds :
    LegalModel (StateOfficeDocumentSealFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 280 "1"
       "处三年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第280条第1款基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第280条第1款基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制、剥夺政治权利与罚金不在本模型。"
     scopeNote := "只核第280条第1款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；其他主刑与附加刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art280_para1_basic_fixed_term_bounds_iff (f : StateOfficeDocumentSealFixedTermFacts) :
    art280Para1BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art280Para1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art280_para1_basic_fixed_term_bounds_negated_iff
    (f : StateOfficeDocumentSealFixedTermFacts) :
    art280Para1BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art280Para1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art280_para1_basic_fixed_term_bounds_edges :
    art280Para1BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art280Para1BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art280Para1BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art280Para1BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art280Para1AggravatedFixedTermBounds :
    LegalModel (StateOfficeDocumentSealFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 280 "1"
       "情节严重的，处三年以上十年以下有期徒刑，并处罚金"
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
     conclusion := "第280条第1款情节严重档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）。"
     scopeNote := "只核第280条第1款情节严重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）；罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art280_para1_aggravated_fixed_term_bounds_iff
    (f : StateOfficeDocumentSealFixedTermFacts) :
    art280Para1AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art280Para1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art280_para1_aggravated_fixed_term_bounds_negated_iff
    (f : StateOfficeDocumentSealFixedTermFacts) :
    art280Para1AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art280Para1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art280_para1_aggravated_fixed_term_bounds_edges :
    art280Para1AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art280Para1AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art280Para1AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art280Para1AggravatedFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

/-! ## 四、第280条第2款：伪造公司、企业、事业单位、人民团体印章罪的构成要件 -/

@[legal_model] structure CompanyInstitutionSealFacts where
  /-- 伪造公司的印章。 -/
  forgesCompanySeal : FactStatus
  /-- 伪造企业的印章。 -/
  forgesEnterpriseSeal : FactStatus
  /-- 伪造事业单位的印章。 -/
  forgesInstitutionSeal : FactStatus
  /-- 伪造人民团体的印章。 -/
  forgesPeopleOrganizationSeal : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art280Para2Elements :
    LegalModel (CompanyInstitutionSealFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 280 "2"
       "伪造公司、企业、事业单位、人民团体的印章的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金。"
     methods := [.literal]
     conclusion := "伪造公司、企业、事业单位、人民团体的印章的，第280条第2款伪造公司、企业、事业单位、人民团体印章罪的构成要件成立；四类单位印章均未伪造的不成立。"
     scopeNote := "只核第280条第2款的构成要件：伪造公司 ∨ 企业 ∨ 事业单位 ∨ 人民团体的印章；“印章”“伪造”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否伪造公司、企业、事业单位或者人民团体的印章。"] },
   fun f => ((f.forgesCompanySeal.or f.forgesEnterpriseSeal).or f.forgesInstitutionSeal).or
     f.forgesPeopleOrganizationSeal⟩

theorem art280_para2_elements_iff (f : CompanyInstitutionSealFacts) :
    art280Para2Elements.expected f = .established ↔
      (f.forgesCompanySeal = .established ∨ f.forgesEnterpriseSeal = .established ∨
        f.forgesInstitutionSeal = .established ∨
          f.forgesPeopleOrganizationSeal = .established) := by
  unfold art280Para2Elements
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art280_para2_elements_negated_iff (f : CompanyInstitutionSealFacts) :
    art280Para2Elements.expected f = .negated ↔
      (f.forgesCompanySeal = .negated ∧ f.forgesEnterpriseSeal = .negated ∧
        f.forgesInstitutionSeal = .negated ∧
          f.forgesPeopleOrganizationSeal = .negated) := by
  unfold art280Para2Elements
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art280_para2_elements_edges :
    art280Para2Elements.expected ⟨.established, .negated, .negated, .negated⟩ = .established ∧
    art280Para2Elements.expected ⟨.negated, .established, .negated, .negated⟩ = .established ∧
    art280Para2Elements.expected ⟨.negated, .negated, .established, .negated⟩ = .established ∧
    art280Para2Elements.expected ⟨.negated, .negated, .negated, .established⟩ = .established ∧
    art280Para2Elements.expected ⟨.negated, .negated, .negated, .negated⟩ = .negated ∧
    art280Para2Elements.expected ⟨.undetermined, .negated, .negated, .negated⟩ = .undetermined ∧
    art280Para2Elements.expected ⟨.undetermined, .established, .negated, .negated⟩ = .established := by
  decide

/-! ## 五、第280条第2款有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure CompanyInstitutionSealFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art280Para2FixedTermBounds :
    LegalModel (CompanyInstitutionSealFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 280 "2"
       "处三年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第280条第2款三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第280条第2款“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制、剥夺政治权利与罚金不在本模型。"
     scopeNote := "只核第280条第2款有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；其他主刑与附加刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art280_para2_fixed_term_bounds_iff (f : CompanyInstitutionSealFixedTermFacts) :
    art280Para2FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art280Para2FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art280_para2_fixed_term_bounds_negated_iff (f : CompanyInstitutionSealFixedTermFacts) :
    art280Para2FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art280Para2FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art280_para2_fixed_term_bounds_edges :
    art280Para2FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art280Para2FixedTermBounds.expected ⟨6⟩ = .established ∧
    art280Para2FixedTermBounds.expected ⟨36⟩ = .established ∧
    art280Para2FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

/-! ## 六、第280条第3款：伪造、变造、买卖居民身份证等身份证件罪的构成要件 -/

@[legal_model] structure IdentityDocumentFacts where
  /-- 伪造居民身份证、护照、社会保障卡、驾驶证等依法可以用于证明身份的证件。 -/
  forgesIdentityDocument : FactStatus
  /-- 变造居民身份证、护照、社会保障卡、驾驶证等依法可以用于证明身份的证件。 -/
  altersIdentityDocument : FactStatus
  /-- 买卖居民身份证、护照、社会保障卡、驾驶证等依法可以用于证明身份的证件。 -/
  tradesIdentityDocument : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art280Para3Elements :
    LegalModel (IdentityDocumentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 280 "3"
       "伪造、变造、买卖居民身份证、护照、社会保障卡、驾驶证等依法可以用于证明身份的证件的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "伪造、变造、买卖居民身份证、护照、社会保障卡、驾驶证等依法可以用于证明身份的证件的，第280条第3款伪造、变造、买卖身份证件罪的构成要件成立；三种行为均不成立的不成立。"
     scopeNote := "只核第280条第3款的构成要件：伪造 ∨ 变造 ∨ 买卖依法可以用于证明身份的证件；“等依法可以用于证明身份的证件”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否伪造、变造或者买卖居民身份证、护照、社会保障卡、驾驶证等依法可以用于证明身份的证件。"] },
   fun f => (f.forgesIdentityDocument.or f.altersIdentityDocument).or
     f.tradesIdentityDocument⟩

theorem art280_para3_elements_iff (f : IdentityDocumentFacts) :
    art280Para3Elements.expected f = .established ↔
      (f.forgesIdentityDocument = .established ∨ f.altersIdentityDocument = .established ∨
        f.tradesIdentityDocument = .established) := by
  unfold art280Para3Elements
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art280_para3_elements_negated_iff (f : IdentityDocumentFacts) :
    art280Para3Elements.expected f = .negated ↔
      (f.forgesIdentityDocument = .negated ∧ f.altersIdentityDocument = .negated ∧
        f.tradesIdentityDocument = .negated) := by
  unfold art280Para3Elements
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art280_para3_elements_edges :
    art280Para3Elements.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art280Para3Elements.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art280Para3Elements.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art280Para3Elements.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art280Para3Elements.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined ∧
    art280Para3Elements.expected ⟨.undetermined, .established, .negated⟩ = .established := by
  decide

/-! ## 七、第280条第3款两档法定刑：基本档与情节严重档 -/

@[legal_model] structure IdentityDocumentPenaltyFacts where
  /-- 第280条第3款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第280条第3款两档法定刑分量：第一分量为“三年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金”基本档，
第二分量为“情节严重的，处三年以上七年以下有期徒刑，并处罚金”情节严重档。 -/
@[legal_model] def art280Para3PenaltyTiers :
    LegalModel (IdentityDocumentPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 280 "3"
       "情节严重的，处三年以上七年以下有期徒刑，并处罚金。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 280 "3"
         "处三年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金",
         .relatedProvision,
         "第280条第3款前半句规定基本档三年以下有期徒刑、拘役、管制或者剥夺政治权利并处罚金；后半句规定情节严重的，处三年以上七年以下有期徒刑，并处罚金。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且不属情节严重的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金；构成要件成立且情节严重的，处三年以上七年以下有期徒刑，并处罚金。"
     scopeNote := "只核第280条第3款的基本档与情节严重档选择；“情节严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第280条第3款构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art280_para3_penalty_tiers_iff (f : IdentityDocumentPenaltyFacts) :
    ((art280Para3PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art280Para3PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art280Para3PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art280_para3_penalty_tiers_negated_iff (f : IdentityDocumentPenaltyFacts) :
    ((art280Para3PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art280Para3PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art280Para3PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art280_para3_penalty_tiers_exclusive (f : IdentityDocumentPenaltyFacts) :
    ¬ ((art280Para3PenaltyTiers.expected f).1 = .established ∧
        (art280Para3PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art280_para3_penalty_tiers_edges :
    (art280Para3PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art280Para3PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art280Para3PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art280Para3PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art280Para3PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art280Para3PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art280Para3PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art280Para3PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 八、第280条第3款有期徒刑幅度：基本档 6–36 月、情节严重档 36–84 月（第45条、第99条） -/

@[legal_model] structure IdentityDocumentFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art280Para3BasicFixedTermBounds :
    LegalModel (IdentityDocumentFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 280 "3"
       "处三年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第280条第3款基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第280条第3款基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制、剥夺政治权利与罚金不在本模型。"
     scopeNote := "只核第280条第3款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；其他主刑与附加刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art280_para3_basic_fixed_term_bounds_iff (f : IdentityDocumentFixedTermFacts) :
    art280Para3BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art280Para3BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art280_para3_basic_fixed_term_bounds_negated_iff
    (f : IdentityDocumentFixedTermFacts) :
    art280Para3BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art280Para3BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art280_para3_basic_fixed_term_bounds_edges :
    art280Para3BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art280Para3BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art280Para3BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art280Para3BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art280Para3AggravatedFixedTermBounds :
    LegalModel (IdentityDocumentFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 280 "3"
       "情节严重的，处三年以上七年以下有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故三年以上七年以下为闭区间 36 至 84 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第280条第3款情节严重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第280条第3款情节严重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）；罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art280_para3_aggravated_fixed_term_bounds_iff
    (f : IdentityDocumentFixedTermFacts) :
    art280Para3AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art280Para3AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art280_para3_aggravated_fixed_term_bounds_negated_iff
    (f : IdentityDocumentFixedTermFacts) :
    art280Para3AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art280Para3AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art280_para3_aggravated_fixed_term_bounds_edges :
    art280Para3AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art280Para3AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art280Para3AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art280Para3AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art280Para1Elements.reading.source.provision.article.base,
        art280Para1Elements.reading.source.provision.paragraph),
      (art280Para1PenaltyTiers.reading.source.provision.article.base,
        art280Para1PenaltyTiers.reading.source.provision.paragraph),
      (art280Para1BasicFixedTermBounds.reading.source.provision.article.base,
        art280Para1BasicFixedTermBounds.reading.source.provision.paragraph),
      (art280Para1AggravatedFixedTermBounds.reading.source.provision.article.base,
        art280Para1AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art280Para2Elements.reading.source.provision.article.base,
        art280Para2Elements.reading.source.provision.paragraph),
      (art280Para2FixedTermBounds.reading.source.provision.article.base,
        art280Para2FixedTermBounds.reading.source.provision.paragraph),
      (art280Para3Elements.reading.source.provision.article.base,
        art280Para3Elements.reading.source.provision.paragraph),
      (art280Para3PenaltyTiers.reading.source.provision.article.base,
        art280Para3PenaltyTiers.reading.source.provision.paragraph),
      (art280Para3BasicFixedTermBounds.reading.source.provision.article.base,
        art280Para3BasicFixedTermBounds.reading.source.provision.paragraph),
      (art280Para3AggravatedFixedTermBounds.reading.source.provision.article.base,
        art280Para3AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(280, "1"), (280, "1"), (280, "1"), (280, "1"), (280, "2"), (280, "2"),
        (280, "3"), (280, "3"), (280, "3"), (280, "3")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art280Para1BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art280Para1AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art280Para2FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art280Para3BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art280Para3AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对两款法定刑档次模型内的辅助法源（同条第1款/第3款基本档）。
example : art280Para1PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [280] := rfl
example : art280Para3PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [280] := rfl

end CnLaw.Semantics.CriminalStateOfficeDocumentSealForgery
