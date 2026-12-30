import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百一十三条：动植物检疫徇私舞弊罪、动植物检疫失职罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第九章第四百一十三条（两款）：

第一款：动植物检疫机关的检疫人员徇私舞弊，伪造检疫结果的，处五年以下有期徒刑或者拘役；造成严重后果的，处五年以上十年以下有期徒刑。
第二款：前款所列人员严重不负责任，对应当检疫的检疫物不检疫，或者延误检疫出证、错误出证，致使国家利益遭受重大损失的，处三年以下有期徒刑或者拘役。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」分别核验第413条两款：
第1款构成要件为“动植物检疫机关的检疫人员徇私舞弊 ∧ 伪造检疫结果”，法定刑分基本档与造成严重后果档（两档互斥）；
第2款构成要件为“前款所列人员严重不负责任 ∧ （对应当检疫的检疫物不检疫 ∨ 延误检疫出证 ∨ 错误出证） ∧ 致使国家利益遭受重大损失”；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月；五年以上十年以下 = 60 至 120 个月；三年以下 = 6 至 36 个月）。
拘役不在本模型。

本模块不认定立法缺陷。“动植物检疫机关的检疫人员”“徇私舞弊”“伪造检疫结果”“严重不负责任”
“应当检疫的检疫物”“延误检疫出证”“错误出证”“严重后果”“重大损失”的认定、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalAnimalPlantQuarantineMalpractice

open CnLaw CnLaw.Organization

/-! ## 一、第413条第1款：动植物检疫徇私舞弊罪的构成要件 -/

@[legal_model] structure AnimalPlantQuarantineMalpracticeFacts where
  /-- 动植物检疫机关的检疫人员徇私舞弊。 -/
  quarantineOfficerEngagesInFavoritismAndMalpractice : FactStatus
  /-- 伪造检疫结果。 -/
  forgesQuarantineResults : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art413Para1Elements :
    LegalModel (AnimalPlantQuarantineMalpracticeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 413 "1"
       "动植物检疫机关的检疫人员徇私舞弊，伪造检疫结果的，处五年以下有期徒刑或者拘役；造成严重后果的，处五年以上十年以下有期徒刑。"
     methods := [.literal]
     conclusion := "动植物检疫机关的检疫人员徇私舞弊 ∧ 伪造检疫结果的，第413条第1款动植物检疫徇私舞弊罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第413条第1款的构成要件：“动植物检疫机关的检疫人员”“徇私舞弊”“伪造检疫结果”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否动植物检疫机关的检疫人员徇私舞弊，是否伪造检疫结果。"] },
   fun f =>
     f.quarantineOfficerEngagesInFavoritismAndMalpractice.and
       f.forgesQuarantineResults⟩

theorem art413_para1_elements_iff (f : AnimalPlantQuarantineMalpracticeFacts) :
    art413Para1Elements.expected f = .established ↔
      f.quarantineOfficerEngagesInFavoritismAndMalpractice = .established ∧
        f.forgesQuarantineResults = .established := by
  unfold art413Para1Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art413_para1_elements_negated_iff (f : AnimalPlantQuarantineMalpracticeFacts) :
    art413Para1Elements.expected f = .negated ↔
      f.quarantineOfficerEngagesInFavoritismAndMalpractice = .negated ∨
        f.forgesQuarantineResults = .negated := by
  unfold art413Para1Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art413_para1_elements_edges :
    art413Para1Elements.expected ⟨.established, .established⟩ = .established ∧
    art413Para1Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art413Para1Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art413Para1Elements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第413条第1款两档法定刑：基本档与造成严重后果档 -/

@[legal_model] structure AnimalPlantQuarantineMalpracticePenaltyFacts where
  /-- 第413条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 造成严重后果。 -/
  causesSeriousConsequences : FactStatus
  deriving DecidableEq, Repr

/-- 第413条第1款两档法定刑分量：第一分量为“五年以下有期徒刑或者拘役”基本档，
第二分量为“造成严重后果的，处五年以上十年以下有期徒刑”加重档。 -/
@[legal_model] def art413PenaltyTiers :
    LegalModel (AnimalPlantQuarantineMalpracticePenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 413 "1"
       "造成严重后果的，处五年以上十年以下有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 413 "1"
         "处五年以下有期徒刑或者拘役",
         .relatedProvision,
         "第413条第1款前半句规定基本档五年以下有期徒刑或者拘役；后半句规定造成严重后果的，处五年以上十年以下有期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且未造成严重后果的，处五年以下有期徒刑或者拘役；构成要件成立且造成严重后果的，处五年以上十年以下有期徒刑。"
     scopeNote := "只核第413条第1款的基本档与造成严重后果档选择；“严重后果”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第413条第1款构成要件是否成立，是否造成严重后果。"] },
   fun f =>
     (f.elementsEstablished.and f.causesSeriousConsequences.not,
      f.elementsEstablished.and f.causesSeriousConsequences)⟩

theorem art413_penalty_tiers_iff (f : AnimalPlantQuarantineMalpracticePenaltyFacts) :
    ((art413PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.causesSeriousConsequences = .negated) ∧
    ((art413PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.causesSeriousConsequences = .established) := by
  unfold art413PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art413_penalty_tiers_negated_iff (f : AnimalPlantQuarantineMalpracticePenaltyFacts) :
    ((art413PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.causesSeriousConsequences = .established) ∧
    ((art413PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.causesSeriousConsequences = .negated) := by
  unfold art413PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art413_penalty_tiers_exclusive (f : AnimalPlantQuarantineMalpracticePenaltyFacts) :
    ¬ ((art413PenaltyTiers.expected f).1 = .established ∧
        (art413PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art413_penalty_tiers_edges :
    (art413PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art413PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art413PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art413PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art413PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art413PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art413PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art413PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第413条第1款有期徒刑幅度：基本档 6–60 月、加重档 60–120 月（第45条、第99条） -/

@[legal_model] structure AnimalPlantQuarantineMalpracticeFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art413BasicFixedTermBounds :
    LegalModel (AnimalPlantQuarantineMalpracticeFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 413 "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第413条第1款基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第413条第1款基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第413条第1款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art413_basic_fixed_term_bounds_iff (f : AnimalPlantQuarantineMalpracticeFixedTermFacts) :
    art413BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art413BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art413_basic_fixed_term_bounds_negated_iff (f : AnimalPlantQuarantineMalpracticeFixedTermFacts) :
    art413BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art413BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art413_basic_fixed_term_bounds_edges :
    art413BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art413BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art413BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art413BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art413AggravatedFixedTermBounds :
    LegalModel (AnimalPlantQuarantineMalpracticeFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 413 "1"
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
     conclusion := "第413条第1款加重档“五年以上十年以下有期徒刑”的宣告刑月数须在 60 至 120 个月之间（含本数）。"
     scopeNote := "只核第413条第1款加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art413_aggravated_fixed_term_bounds_iff (f : AnimalPlantQuarantineMalpracticeFixedTermFacts) :
    art413AggravatedFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art413AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art413_aggravated_fixed_term_bounds_negated_iff
    (f : AnimalPlantQuarantineMalpracticeFixedTermFacts) :
    art413AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 120 < f.sentencedMonths := by
  unfold art413AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art413_aggravated_fixed_term_bounds_edges :
    art413AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art413AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art413AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art413AggravatedFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

/-! ## 四、第413条第2款：动植物检疫失职罪的构成要件 -/

@[legal_model] structure AnimalPlantQuarantineNegligenceFacts where
  /-- 前款所列人员严重不负责任。 -/
  quarantineStaffGrosslyNegligent : FactStatus
  /-- 对应当检疫的检疫物不检疫。 -/
  failsToQuarantineItemsSubjectToQuarantine : FactStatus
  /-- 延误检疫出证。 -/
  delaysIssuingQuarantineCertificate : FactStatus
  /-- 错误出证。 -/
  issuesIncorrectQuarantineCertificate : FactStatus
  /-- 致使国家利益遭受重大损失。 -/
  causesMajorLossToStateInterests : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art413Para2Elements :
    LegalModel (AnimalPlantQuarantineNegligenceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 413 "2"
       "前款所列人员严重不负责任，对应当检疫的检疫物不检疫，或者延误检疫出证、错误出证，致使国家利益遭受重大损失的，处三年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "前款所列人员严重不负责任 ∧ （对应当检疫的检疫物不检疫 ∨ 延误检疫出证 ∨ 错误出证） ∧ 致使国家利益遭受重大损失的，第413条第2款动植物检疫失职罪的构成要件成立；不满足任一要件的不成立。"
     scopeNote := "只核第413条第2款的构成要件：“严重不负责任”“应当检疫的检疫物”“延误检疫出证”“错误出证”“重大损失”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否前款所列人员严重不负责任，是否对应当检疫的检疫物不检疫、延误检疫出证或者错误出证，是否致使国家利益遭受重大损失。"] },
   fun f =>
     (f.quarantineStaffGrosslyNegligent.and
       ((f.failsToQuarantineItemsSubjectToQuarantine.or f.delaysIssuingQuarantineCertificate).or
         f.issuesIncorrectQuarantineCertificate)).and f.causesMajorLossToStateInterests⟩

theorem art413_para2_elements_iff (f : AnimalPlantQuarantineNegligenceFacts) :
    art413Para2Elements.expected f = .established ↔
      (f.quarantineStaffGrosslyNegligent = .established ∧
        (f.failsToQuarantineItemsSubjectToQuarantine = .established ∨
          f.delaysIssuingQuarantineCertificate = .established ∨
            f.issuesIncorrectQuarantineCertificate = .established) ∧
        f.causesMajorLossToStateInterests = .established) := by
  unfold art413Para2Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art413_para2_elements_negated_iff (f : AnimalPlantQuarantineNegligenceFacts) :
    art413Para2Elements.expected f = .negated ↔
      (f.quarantineStaffGrosslyNegligent = .negated ∨
        (f.failsToQuarantineItemsSubjectToQuarantine = .negated ∧
          f.delaysIssuingQuarantineCertificate = .negated ∧
            f.issuesIncorrectQuarantineCertificate = .negated) ∨
        f.causesMajorLossToStateInterests = .negated) := by
  unfold art413Para2Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art413_para2_elements_edges :
    art413Para2Elements.expected
        ⟨.established, .established, .negated, .negated, .established⟩ = .established ∧
    art413Para2Elements.expected
        ⟨.established, .negated, .established, .negated, .established⟩ = .established ∧
    art413Para2Elements.expected
        ⟨.established, .negated, .negated, .established, .established⟩ = .established ∧
    art413Para2Elements.expected
        ⟨.established, .negated, .negated, .negated, .established⟩ = .negated ∧
    art413Para2Elements.expected
        ⟨.negated, .established, .negated, .negated, .established⟩ = .negated ∧
    art413Para2Elements.expected
        ⟨.established, .established, .negated, .negated, .negated⟩ = .negated ∧
    art413Para2Elements.expected
        ⟨.established, .undetermined, .negated, .negated, .established⟩ = .undetermined ∧
    art413Para2Elements.expected
        ⟨.established, .undetermined, .negated, .negated, .undetermined⟩ = .undetermined := by
  decide

/-! ## 五、第413条第2款有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure AnimalPlantQuarantineNegligenceFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art413Para2FixedTermBounds :
    LegalModel (AnimalPlantQuarantineNegligenceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 413 "2"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第413条第2款三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第413条第2款“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第413条第2款有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art413_para2_fixed_term_bounds_iff (f : AnimalPlantQuarantineNegligenceFixedTermFacts) :
    art413Para2FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art413Para2FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art413_para2_fixed_term_bounds_negated_iff (f : AnimalPlantQuarantineNegligenceFixedTermFacts) :
    art413Para2FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art413Para2FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art413_para2_fixed_term_bounds_edges :
    art413Para2FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art413Para2FixedTermBounds.expected ⟨6⟩ = .established ∧
    art413Para2FixedTermBounds.expected ⟨36⟩ = .established ∧
    art413Para2FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art413Para1Elements.reading.source.provision.article.base,
        art413Para1Elements.reading.source.provision.paragraph),
      (art413PenaltyTiers.reading.source.provision.article.base,
        art413PenaltyTiers.reading.source.provision.paragraph),
      (art413BasicFixedTermBounds.reading.source.provision.article.base,
        art413BasicFixedTermBounds.reading.source.provision.paragraph),
      (art413AggravatedFixedTermBounds.reading.source.provision.article.base,
        art413AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art413Para2Elements.reading.source.provision.article.base,
        art413Para2Elements.reading.source.provision.paragraph),
      (art413Para2FixedTermBounds.reading.source.provision.article.base,
        art413Para2FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(413, "1"), (413, "1"), (413, "1"), (413, "1"), (413, "2"), (413, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art413BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art413AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art413Para2FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条第1款基本档）。
example : art413PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [413] := rfl

end CnLaw.Semantics.CriminalAnimalPlantQuarantineMalpractice
