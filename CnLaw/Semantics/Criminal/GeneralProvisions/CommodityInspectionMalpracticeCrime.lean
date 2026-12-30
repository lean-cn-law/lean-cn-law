import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百一十二条：商检徇私舞弊罪、商检失职罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第九章第四百一十二条（两款）：

第一款：国家商检部门、商检机构的工作人员徇私舞弊，伪造检验结果的，处五年以下有期徒刑或者拘役；造成严重后果的，处五年以上十年以下有期徒刑。
第二款：前款所列人员严重不负责任，对应当检验的物品不检验，或者延误检验出证、错误出证，致使国家利益遭受重大损失的，处三年以下有期徒刑或者拘役。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」分别核验第412条两款：
第1款构成要件为“国家商检部门、商检机构的工作人员徇私舞弊 ∧ 伪造检验结果”，法定刑分基本档与造成严重后果档（两档互斥）；
第2款构成要件为“前款所列人员严重不负责任 ∧ （对应当检验的物品不检验 ∨ 延误检验出证 ∨ 错误出证） ∧ 致使国家利益遭受重大损失”；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月；五年以上十年以下 = 60 至 120 个月；三年以下 = 6 至 36 个月）。
拘役不在本模型。

本模块不认定立法缺陷。“国家商检部门、商检机构的工作人员”“徇私舞弊”“伪造检验结果”“严重不负责任”
“应当检验的物品”“延误检验出证”“错误出证”“严重后果”“重大损失”的认定、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalCommodityInspectionMalpractice

open CnLaw CnLaw.Organization

/-! ## 一、第412条第1款：商检徇私舞弊罪的构成要件 -/

@[legal_model] structure CommodityInspectionMalpracticeFacts where
  /-- 国家商检部门、商检机构的工作人员徇私舞弊。 -/
  engagesInFavoritismAndMalpractice : FactStatus
  /-- 伪造检验结果。 -/
  forgesInspectionResults : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art412Para1Elements :
    LegalModel (CommodityInspectionMalpracticeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 412 "1"
       "国家商检部门、商检机构的工作人员徇私舞弊，伪造检验结果的，处五年以下有期徒刑或者拘役；造成严重后果的，处五年以上十年以下有期徒刑。"
     methods := [.literal]
     conclusion := "国家商检部门、商检机构的工作人员徇私舞弊 ∧ 伪造检验结果的，第412条第1款商检徇私舞弊罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第412条第1款的构成要件：“国家商检部门、商检机构的工作人员”“徇私舞弊”“伪造检验结果”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国家商检部门、商检机构的工作人员徇私舞弊，是否伪造检验结果。"] },
   fun f => f.engagesInFavoritismAndMalpractice.and f.forgesInspectionResults⟩

theorem art412_para1_elements_iff (f : CommodityInspectionMalpracticeFacts) :
    art412Para1Elements.expected f = .established ↔
      f.engagesInFavoritismAndMalpractice = .established ∧
        f.forgesInspectionResults = .established := by
  unfold art412Para1Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art412_para1_elements_negated_iff (f : CommodityInspectionMalpracticeFacts) :
    art412Para1Elements.expected f = .negated ↔
      f.engagesInFavoritismAndMalpractice = .negated ∨
        f.forgesInspectionResults = .negated := by
  unfold art412Para1Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art412_para1_elements_edges :
    art412Para1Elements.expected ⟨.established, .established⟩ = .established ∧
    art412Para1Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art412Para1Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art412Para1Elements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第412条第1款两档法定刑：基本档与造成严重后果档 -/

@[legal_model] structure CommodityInspectionMalpracticePenaltyFacts where
  /-- 第412条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 造成严重后果。 -/
  causesSeriousConsequences : FactStatus
  deriving DecidableEq, Repr

/-- 第412条第1款两档法定刑分量：第一分量为“五年以下有期徒刑或者拘役”基本档，
第二分量为“造成严重后果的，处五年以上十年以下有期徒刑”加重档。 -/
@[legal_model] def art412PenaltyTiers :
    LegalModel (CommodityInspectionMalpracticePenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 412 "1"
       "造成严重后果的，处五年以上十年以下有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 412 "1"
         "处五年以下有期徒刑或者拘役",
         .relatedProvision,
         "第412条第1款前半句规定基本档五年以下有期徒刑或者拘役；后半句规定造成严重后果的，处五年以上十年以下有期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且未造成严重后果的，处五年以下有期徒刑或者拘役；构成要件成立且造成严重后果的，处五年以上十年以下有期徒刑。"
     scopeNote := "只核第412条第1款的基本档与造成严重后果档选择；“严重后果”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第412条第1款构成要件是否成立，是否造成严重后果。"] },
   fun f =>
     (f.elementsEstablished.and f.causesSeriousConsequences.not,
      f.elementsEstablished.and f.causesSeriousConsequences)⟩

theorem art412_penalty_tiers_iff (f : CommodityInspectionMalpracticePenaltyFacts) :
    ((art412PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.causesSeriousConsequences = .negated) ∧
    ((art412PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.causesSeriousConsequences = .established) := by
  unfold art412PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art412_penalty_tiers_negated_iff (f : CommodityInspectionMalpracticePenaltyFacts) :
    ((art412PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.causesSeriousConsequences = .established) ∧
    ((art412PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.causesSeriousConsequences = .negated) := by
  unfold art412PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art412_penalty_tiers_exclusive (f : CommodityInspectionMalpracticePenaltyFacts) :
    ¬ ((art412PenaltyTiers.expected f).1 = .established ∧
        (art412PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art412_penalty_tiers_edges :
    (art412PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art412PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art412PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art412PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art412PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art412PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art412PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art412PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第412条第1款有期徒刑幅度：基本档 6–60 月、加重档 60–120 月（第45条、第99条） -/

@[legal_model] structure CommodityInspectionMalpracticeFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art412BasicFixedTermBounds :
    LegalModel (CommodityInspectionMalpracticeFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 412 "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第412条第1款基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第412条第1款基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第412条第1款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art412_basic_fixed_term_bounds_iff (f : CommodityInspectionMalpracticeFixedTermFacts) :
    art412BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art412BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art412_basic_fixed_term_bounds_negated_iff (f : CommodityInspectionMalpracticeFixedTermFacts) :
    art412BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art412BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art412_basic_fixed_term_bounds_edges :
    art412BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art412BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art412BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art412BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art412AggravatedFixedTermBounds :
    LegalModel (CommodityInspectionMalpracticeFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 412 "1"
       "造成严重后果的，处五年以上十年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故五年以上十年以下为闭区间 60 至 120 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第412条第1款加重档“五年以上十年以下有期徒刑”的宣告刑月数须在 60 至 120 个月之间（含本数）。"
     scopeNote := "只核第412条第1款加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art412_aggravated_fixed_term_bounds_iff (f : CommodityInspectionMalpracticeFixedTermFacts) :
    art412AggravatedFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art412AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art412_aggravated_fixed_term_bounds_negated_iff
    (f : CommodityInspectionMalpracticeFixedTermFacts) :
    art412AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 120 < f.sentencedMonths := by
  unfold art412AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art412_aggravated_fixed_term_bounds_edges :
    art412AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art412AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art412AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art412AggravatedFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

/-! ## 四、第412条第2款：商检失职罪的构成要件 -/

@[legal_model] structure CommodityInspectionNegligenceFacts where
  /-- 前款所列人员严重不负责任。 -/
  inspectionStaffGrosslyNegligent : FactStatus
  /-- 对应当检验的物品不检验。 -/
  failsToInspectItemsSubjectToInspection : FactStatus
  /-- 延误检验出证。 -/
  delaysIssuingInspectionCertificate : FactStatus
  /-- 错误出证。 -/
  issuesIncorrectInspectionCertificate : FactStatus
  /-- 致使国家利益遭受重大损失。 -/
  causesMajorLossToStateInterests : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art412Para2Elements :
    LegalModel (CommodityInspectionNegligenceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 412 "2"
       "前款所列人员严重不负责任，对应当检验的物品不检验，或者延误检验出证、错误出证，致使国家利益遭受重大损失的，处三年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "前款所列人员严重不负责任 ∧ （对应当检验的物品不检验 ∨ 延误检验出证 ∨ 错误出证） ∧ 致使国家利益遭受重大损失的，第412条第2款商检失职罪的构成要件成立；不满足任一要件的不成立。"
     scopeNote := "只核第412条第2款的构成要件：“严重不负责任”“应当检验的物品”“延误检验出证”“错误出证”“重大损失”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否前款所列人员严重不负责任，是否对应当检验的物品不检验、延误检验出证或者错误出证，是否致使国家利益遭受重大损失。"] },
   fun f =>
     (f.inspectionStaffGrosslyNegligent.and
       ((f.failsToInspectItemsSubjectToInspection.or f.delaysIssuingInspectionCertificate).or
         f.issuesIncorrectInspectionCertificate)).and f.causesMajorLossToStateInterests⟩

theorem art412_para2_elements_iff (f : CommodityInspectionNegligenceFacts) :
    art412Para2Elements.expected f = .established ↔
      (f.inspectionStaffGrosslyNegligent = .established ∧
        (f.failsToInspectItemsSubjectToInspection = .established ∨
          f.delaysIssuingInspectionCertificate = .established ∨
            f.issuesIncorrectInspectionCertificate = .established) ∧
        f.causesMajorLossToStateInterests = .established) := by
  unfold art412Para2Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art412_para2_elements_negated_iff (f : CommodityInspectionNegligenceFacts) :
    art412Para2Elements.expected f = .negated ↔
      (f.inspectionStaffGrosslyNegligent = .negated ∨
        (f.failsToInspectItemsSubjectToInspection = .negated ∧
          f.delaysIssuingInspectionCertificate = .negated ∧
            f.issuesIncorrectInspectionCertificate = .negated) ∨
        f.causesMajorLossToStateInterests = .negated) := by
  unfold art412Para2Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art412_para2_elements_edges :
    art412Para2Elements.expected
        ⟨.established, .established, .negated, .negated, .established⟩ = .established ∧
    art412Para2Elements.expected
        ⟨.established, .negated, .established, .negated, .established⟩ = .established ∧
    art412Para2Elements.expected
        ⟨.established, .negated, .negated, .established, .established⟩ = .established ∧
    art412Para2Elements.expected
        ⟨.established, .negated, .negated, .negated, .established⟩ = .negated ∧
    art412Para2Elements.expected
        ⟨.negated, .established, .negated, .negated, .established⟩ = .negated ∧
    art412Para2Elements.expected
        ⟨.established, .established, .negated, .negated, .negated⟩ = .negated ∧
    art412Para2Elements.expected
        ⟨.established, .undetermined, .negated, .negated, .established⟩ = .undetermined ∧
    art412Para2Elements.expected
        ⟨.established, .undetermined, .negated, .negated, .undetermined⟩ = .undetermined := by
  decide

/-! ## 五、第412条第2款有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure CommodityInspectionNegligenceFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art412Para2FixedTermBounds :
    LegalModel (CommodityInspectionNegligenceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 412 "2"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第412条第2款三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第412条第2款“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第412条第2款有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art412_para2_fixed_term_bounds_iff (f : CommodityInspectionNegligenceFixedTermFacts) :
    art412Para2FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art412Para2FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art412_para2_fixed_term_bounds_negated_iff (f : CommodityInspectionNegligenceFixedTermFacts) :
    art412Para2FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art412Para2FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art412_para2_fixed_term_bounds_edges :
    art412Para2FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art412Para2FixedTermBounds.expected ⟨6⟩ = .established ∧
    art412Para2FixedTermBounds.expected ⟨36⟩ = .established ∧
    art412Para2FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art412Para1Elements.reading.source.provision.article.base,
        art412Para1Elements.reading.source.provision.paragraph),
      (art412PenaltyTiers.reading.source.provision.article.base,
        art412PenaltyTiers.reading.source.provision.paragraph),
      (art412BasicFixedTermBounds.reading.source.provision.article.base,
        art412BasicFixedTermBounds.reading.source.provision.paragraph),
      (art412AggravatedFixedTermBounds.reading.source.provision.article.base,
        art412AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art412Para2Elements.reading.source.provision.article.base,
        art412Para2Elements.reading.source.provision.paragraph),
      (art412Para2FixedTermBounds.reading.source.provision.article.base,
        art412Para2FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(412, "1"), (412, "1"), (412, "1"), (412, "1"), (412, "2"), (412, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art412BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art412AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art412Para2FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条第1款基本档）。
example : art412PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [412] := rfl

end CnLaw.Semantics.CriminalCommodityInspectionMalpractice
