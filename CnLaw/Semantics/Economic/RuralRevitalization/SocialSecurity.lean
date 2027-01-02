import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国乡村振兴促进法》第五十四条：统筹社会保障与社会救助

现行《中华人民共和国乡村振兴促进法》（`cn_05_060`，2021-04-29 通过，2021-06-01 施行）第五十四条分三款：

第一款：国家完善城乡统筹的社会保障制度，建立健全保障机制，支持乡村提高社会保障管理服务水平；建立健全城乡居民基本养老保险待遇确定和基础养老金标准正常调整机制，确保城乡居民基本养老保险待遇随经济社会发展逐步提高。

第二款：国家支持农民按照规定参加城乡居民基本养老保险、基本医疗保险，鼓励具备条件的灵活就业人员和农业产业化从业人员参加职工基本养老保险、职工基本医疗保险等社会保险。

第三款：国家推进城乡最低生活保障制度统筹发展，提高农村特困人员供养等社会救助水平，加强对农村留守儿童、妇女和老年人以及残疾人、困境儿童的关爱服务，支持发展农村普惠型养老服务和互助性养老。

本模块按款分别建模：第1款五项任务合取，第2款两项支持鼓励合取，第3款四项任务合取。
本模块不认定立法缺陷；各项任务是否履行，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.RuralRevitalization.SocialSecurity

open CnLaw CnLaw.Organization

@[legal_model] structure Paragraph1Facts where
  /-- 完善城乡统筹的社会保障制度。 -/
  improvesUrbanRuralCoordinatedSocialSecuritySystem : FactStatus
  /-- 建立健全保障机制。 -/
  establishesSoundSafeguardMechanism : FactStatus
  /-- 支持乡村提高社会保障管理服务水平。 -/
  supportsRuralSocialSecurityManagementAndServiceLevelImprovement : FactStatus
  /-- 建立健全城乡居民基本养老保险待遇确定和基础养老金标准正常调整机制。 -/
  establishesBasicPensionBenefitDeterminationAndAdjustmentMechanism : FactStatus
  /-- 确保城乡居民基本养老保险待遇随经济社会发展逐步提高。 -/
  ensuresBasicPensionBenefitsRaiseWithEconomicAndSocialDevelopment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art54Paragraph1 :
    LegalModel (Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 54 "1"
       "国家完善城乡统筹的社会保障制度，建立健全保障机制，支持乡村提高社会保障管理服务水平；建立健全城乡居民基本养老保险待遇确定和基础养老金标准正常调整机制，确保城乡居民基本养老保险待遇随经济社会发展逐步提高。"
     methods := [.literal]
     conclusion := "第54条第1款五项任务全部成立的，第1款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第54条第1款五项任务：各项是否履行由外部事实或有权解释核定。"
     externalFacts := ["是否完善城乡统筹的社会保障制度", "是否建立健全保障机制", "是否支持乡村提高社会保障管理服务水平", "是否建立健全城乡居民基本养老保险待遇确定和基础养老金标准正常调整机制", "是否确保城乡居民基本养老保险待遇随经济社会发展逐步提高"] },
   fun f =>
     ((f.improvesUrbanRuralCoordinatedSocialSecuritySystem.and
        f.establishesSoundSafeguardMechanism).and
        f.supportsRuralSocialSecurityManagementAndServiceLevelImprovement).and
        (f.establishesBasicPensionBenefitDeterminationAndAdjustmentMechanism.and
          f.ensuresBasicPensionBenefitsRaiseWithEconomicAndSocialDevelopment)⟩

theorem art54_paragraph1_iff (f : Paragraph1Facts) :
    art54Paragraph1.expected f = .established ↔
      (f.improvesUrbanRuralCoordinatedSocialSecuritySystem = .established ∧
        f.establishesSoundSafeguardMechanism = .established ∧
        f.supportsRuralSocialSecurityManagementAndServiceLevelImprovement = .established ∧
        f.establishesBasicPensionBenefitDeterminationAndAdjustmentMechanism = .established ∧
        f.ensuresBasicPensionBenefitsRaiseWithEconomicAndSocialDevelopment = .established) := by
  unfold art54Paragraph1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art54_paragraph1_negated_iff (f : Paragraph1Facts) :
    art54Paragraph1.expected f = .negated ↔
      (f.improvesUrbanRuralCoordinatedSocialSecuritySystem = .negated ∨
        f.establishesSoundSafeguardMechanism = .negated ∨
        f.supportsRuralSocialSecurityManagementAndServiceLevelImprovement = .negated ∨
        f.establishesBasicPensionBenefitDeterminationAndAdjustmentMechanism = .negated ∨
        f.ensuresBasicPensionBenefitsRaiseWithEconomicAndSocialDevelopment = .negated) := by
  unfold art54Paragraph1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art54_paragraph1_edges :
    art54Paragraph1.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art54Paragraph1.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art54Paragraph1.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art54Paragraph1.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art54Paragraph1.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art54Paragraph1.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art54Paragraph1.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph2Facts where
  /-- 支持农民按照规定参加城乡居民基本养老保险、基本医疗保险。 -/
  supportsFarmersEnrollmentInUrbanRuralResidentBasicPensionAndMedicalInsurance : FactStatus
  /-- 鼓励具备条件的灵活就业人员和农业产业化从业人员参加职工基本养老保险、职工基本医疗保险等社会保险。 -/
  encouragesEligibleFlexibleEmploymentAndAgriculturalIndustrializationWorkersToJoinEmployeeSocialInsurance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art54Paragraph2 :
    LegalModel (Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 54 "2"
       "国家支持农民按照规定参加城乡居民基本养老保险、基本医疗保险，鼓励具备条件的灵活就业人员和农业产业化从业人员参加职工基本养老保险、职工基本医疗保险等社会保险。"
     methods := [.literal]
     conclusion := "第54条第2款两项支持鼓励均成立的，第2款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第54条第2款两项任务：参加社会保险的“按照规定”“具备条件”及“等社会保险”的认定由外部事实或有权解释核定；鼓励非强制。"
     externalFacts := ["是否支持农民按照规定参加城乡居民基本养老保险、基本医疗保险", "是否鼓励具备条件的灵活就业人员和农业产业化从业人员参加职工基本养老保险、职工基本医疗保险等社会保险"] },
   fun f =>
     f.supportsFarmersEnrollmentInUrbanRuralResidentBasicPensionAndMedicalInsurance.and
       f.encouragesEligibleFlexibleEmploymentAndAgriculturalIndustrializationWorkersToJoinEmployeeSocialInsurance⟩

theorem art54_paragraph2_iff (f : Paragraph2Facts) :
    art54Paragraph2.expected f = .established ↔
      (f.supportsFarmersEnrollmentInUrbanRuralResidentBasicPensionAndMedicalInsurance = .established ∧
        f.encouragesEligibleFlexibleEmploymentAndAgriculturalIndustrializationWorkersToJoinEmployeeSocialInsurance = .established) := by
  unfold art54Paragraph2
  simp only [FactStatus.and_eq_established_iff]

theorem art54_paragraph2_negated_iff (f : Paragraph2Facts) :
    art54Paragraph2.expected f = .negated ↔
      (f.supportsFarmersEnrollmentInUrbanRuralResidentBasicPensionAndMedicalInsurance = .negated ∨
        f.encouragesEligibleFlexibleEmploymentAndAgriculturalIndustrializationWorkersToJoinEmployeeSocialInsurance = .negated) := by
  unfold art54Paragraph2
  simp only [FactStatus.and_eq_negated_iff]

theorem art54_paragraph2_edges :
    art54Paragraph2.expected ⟨.established, .established⟩ = .established ∧
    art54Paragraph2.expected ⟨.negated, .established⟩ = .negated ∧
    art54Paragraph2.expected ⟨.established, .negated⟩ = .negated ∧
    art54Paragraph2.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph3Facts where
  /-- 推进城乡最低生活保障制度统筹发展。 -/
  promotesCoordinatedUrbanRuralMinimumLivingGuaranteeSystem : FactStatus
  /-- 提高农村特困人员供养等社会救助水平。 -/
  raisesRuralSocialAssistanceLevelForPersonsInExtremePoverty : FactStatus
  /-- 加强对农村留守儿童、妇女和老年人以及残疾人、困境儿童的关爱服务。 -/
  strengthensCareServicesForLeftBehindChildrenWomenElderlyDisabledAndChildrenInDifficulty : FactStatus
  /-- 支持发展农村普惠型养老服务和互助性养老。 -/
  supportsDevelopmentOfInclusiveAndMutualAidElderlyCareServicesInRuralAreas : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art54Paragraph3 :
    LegalModel (Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 54 "3"
       "国家推进城乡最低生活保障制度统筹发展，提高农村特困人员供养等社会救助水平，加强对农村留守儿童、妇女和老年人以及残疾人、困境儿童的关爱服务，支持发展农村普惠型养老服务和互助性养老。"
     methods := [.literal]
     conclusion := "第54条第3款四项任务全部成立的，第3款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第54条第3款四项任务：关爱服务受保护群体、社会救助及普惠型养老服务的认定由外部事实或有权解释核定；“等社会救助”为不穷尽列举。"
     externalFacts := ["是否推进城乡最低生活保障制度统筹发展", "是否提高农村特困人员供养等社会救助水平", "是否加强对农村留守儿童、妇女和老年人以及残疾人、困境儿童的关爱服务", "是否支持发展农村普惠型养老服务和互助性养老"] },
   fun f =>
     (f.promotesCoordinatedUrbanRuralMinimumLivingGuaranteeSystem.and
        f.raisesRuralSocialAssistanceLevelForPersonsInExtremePoverty).and
        (f.strengthensCareServicesForLeftBehindChildrenWomenElderlyDisabledAndChildrenInDifficulty.and
          f.supportsDevelopmentOfInclusiveAndMutualAidElderlyCareServicesInRuralAreas)⟩

theorem art54_paragraph3_iff (f : Paragraph3Facts) :
    art54Paragraph3.expected f = .established ↔
      (f.promotesCoordinatedUrbanRuralMinimumLivingGuaranteeSystem = .established ∧
        f.raisesRuralSocialAssistanceLevelForPersonsInExtremePoverty = .established ∧
        f.strengthensCareServicesForLeftBehindChildrenWomenElderlyDisabledAndChildrenInDifficulty = .established ∧
        f.supportsDevelopmentOfInclusiveAndMutualAidElderlyCareServicesInRuralAreas = .established) := by
  unfold art54Paragraph3
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art54_paragraph3_negated_iff (f : Paragraph3Facts) :
    art54Paragraph3.expected f = .negated ↔
      (f.promotesCoordinatedUrbanRuralMinimumLivingGuaranteeSystem = .negated ∨
        f.raisesRuralSocialAssistanceLevelForPersonsInExtremePoverty = .negated ∨
        f.strengthensCareServicesForLeftBehindChildrenWomenElderlyDisabledAndChildrenInDifficulty = .negated ∨
        f.supportsDevelopmentOfInclusiveAndMutualAidElderlyCareServicesInRuralAreas = .negated) := by
  unfold art54Paragraph3
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art54_paragraph3_edges :
    art54Paragraph3.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art54Paragraph3.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art54Paragraph3.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art54Paragraph3.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art54Paragraph3.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art54Paragraph3.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art54Paragraph1.reading.source.provision.article.base,
        art54Paragraph1.reading.source.provision.paragraph),
     (art54Paragraph2.reading.source.provision.article.base,
        art54Paragraph2.reading.source.provision.paragraph),
     (art54Paragraph3.reading.source.provision.article.base,
        art54Paragraph3.reading.source.provision.paragraph)] =
      [(54, "1"), (54, "2"), (54, "3")] := rfl

end CnLaw.Semantics.Economic.RuralRevitalization.SocialSecurity
