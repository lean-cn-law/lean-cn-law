import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第三十六条：法治道德教育与因人施教

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第三十六条：

社区矫正机构根据需要，对社区矫正对象进行法治、道德等教育，增强其法治观念，提高其道德素质和悔罪意识。

对社区矫正对象的教育应当根据其个体特征、日常表现等实际情况，充分考虑其工作和生活情况，因人施教。

本模块核验第36条的两组要件：
教育内容：根据需要 ∧ 进行法治、道德等教育 ∧ 增强法治观念 ∧ 提高道德素质和悔罪意识 → 第36条第一款要求成立；
因人施教：根据个体特征、日常表现等实际情况 ∧ 充分考虑工作和生活情况 ∧ 因人施教 → 第36条第二款要求成立。
“根据需要”“法治、道德等教育”“法治观念”“道德素质和悔罪意识”“个体特征、日常表现等实际情况”“因人施教”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.EducationContent

open CnLaw CnLaw.Organization

/-! ## 一、第36条第一款：法治、道德等教育的内容与目标 -/

@[legal_model] structure EducationContentFacts where
  /-- 根据需要。 -/
  asNeeded : FactStatus
  /-- 进行法治、道德等教育。 -/
  conductsLegalAndMoralEducation : FactStatus
  /-- 增强法治观念。 -/
  enhancesRuleOfLawConcept : FactStatus
  /-- 提高道德素质和悔罪意识。 -/
  improvesMoralQualityAndRemorse : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art36EducationContent :
    LegalModel (EducationContentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 36 "1"
       "社区矫正机构根据需要，对社区矫正对象进行法治、道德等教育，增强其法治观念，提高其道德素质和悔罪意识。"
     methods := [.literal]
     conclusion := "根据需要 ∧ 进行法治、道德等教育 ∧ 增强法治观念 ∧ 提高道德素质和悔罪意识的，第36条第一款要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第36条第一款教育内容与目标的四要件：“根据需要”“法治、道德等教育”“法治观念”“道德素质和悔罪意识”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否根据需要，是否进行法治、道德等教育，是否增强法治观念，是否提高道德素质和悔罪意识。"] },
   fun f =>
     ((f.asNeeded.and f.conductsLegalAndMoralEducation).and
        f.enhancesRuleOfLawConcept).and f.improvesMoralQualityAndRemorse⟩

theorem art36_education_content_iff (f : EducationContentFacts) :
    art36EducationContent.expected f = .established ↔
      (f.asNeeded = .established ∧
        f.conductsLegalAndMoralEducation = .established ∧
        f.enhancesRuleOfLawConcept = .established ∧
        f.improvesMoralQualityAndRemorse = .established) := by
  unfold art36EducationContent
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art36_education_content_negated_iff (f : EducationContentFacts) :
    art36EducationContent.expected f = .negated ↔
      (f.asNeeded = .negated ∨
        f.conductsLegalAndMoralEducation = .negated ∨
        f.enhancesRuleOfLawConcept = .negated ∨
        f.improvesMoralQualityAndRemorse = .negated) := by
  unfold art36EducationContent
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art36_education_content_edges :
    art36EducationContent.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art36EducationContent.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art36EducationContent.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art36EducationContent.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art36EducationContent.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art36EducationContent.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第36条第二款：结合实际情况因人施教 -/

@[legal_model] structure IndividualizedEducationFacts where
  /-- 根据个体特征、日常表现等实际情况。 -/
  basedOnIndividualCharacteristicsAndPerformance : FactStatus
  /-- 充分考虑其工作和生活情况。 -/
  fullyConsidersWorkAndLife : FactStatus
  /-- 因人施教。 -/
  teachesAccordingToAptitude : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art36IndividualizedEducation :
    LegalModel (IndividualizedEducationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 36 "2"
       "对社区矫正对象的教育应当根据其个体特征、日常表现等实际情况，充分考虑其工作和生活情况，因人施教。"
     methods := [.literal]
     conclusion := "根据个体特征、日常表现等实际情况 ∧ 充分考虑工作和生活情况 ∧ 因人施教的，第36条第二款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第36条第二款因人施教的三要件：“个体特征、日常表现等实际情况”“充分考虑其工作和生活情况”“因人施教”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否根据个体特征、日常表现等实际情况，是否充分考虑其工作和生活情况，是否因人施教。"] },
   fun f =>
     (f.basedOnIndividualCharacteristicsAndPerformance.and
        f.fullyConsidersWorkAndLife).and f.teachesAccordingToAptitude⟩

theorem art36_individualized_education_iff (f : IndividualizedEducationFacts) :
    art36IndividualizedEducation.expected f = .established ↔
      (f.basedOnIndividualCharacteristicsAndPerformance = .established ∧
        f.fullyConsidersWorkAndLife = .established ∧
        f.teachesAccordingToAptitude = .established) := by
  unfold art36IndividualizedEducation
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art36_individualized_education_negated_iff (f : IndividualizedEducationFacts) :
    art36IndividualizedEducation.expected f = .negated ↔
      (f.basedOnIndividualCharacteristicsAndPerformance = .negated ∨
        f.fullyConsidersWorkAndLife = .negated ∨
        f.teachesAccordingToAptitude = .negated) := by
  unfold art36IndividualizedEducation
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art36_individualized_education_edges :
    art36IndividualizedEducation.expected ⟨.established, .established, .established⟩ = .established ∧
    art36IndividualizedEducation.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art36IndividualizedEducation.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art36IndividualizedEducation.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art36IndividualizedEducation.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art36EducationContent.reading.source.provision.article.base,
        art36EducationContent.reading.source.provision.paragraph),
      (art36IndividualizedEducation.reading.source.provision.article.base,
        art36IndividualizedEducation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(36, "1"), (36, "2")] := rfl

end CnLaw.Semantics.CommunityCorrections.EducationContent
