import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国黑土地保护法》第十一条：黑土地保护科技支撑

现行《中华人民共和国黑土地保护法》（`cn_07_021`，2022-06-24 通过，2022-08-01 施行）第十一条分四款：

第一款：国家采取措施加强黑土地保护的科技支撑能力建设，将黑土地保护、治理、修复和利用的科技创新作为重点支持领域；鼓励高等学校、科研机构和农业技术推广机构等协同开展科技攻关。县级以上人民政府应当鼓励和支持水土保持、防风固沙、土壤改良、地力培肥、生态保护等科学研究和科研成果推广应用。

第二款：有关耕地质量监测保护和农业技术推广机构应当对农业生产经营者保护黑土地进行技术培训、提供指导服务。

第三款：国家鼓励企业、高等学校、职业学校、科研机构、科学技术社会团体、农民专业合作社、农业社会化服务组织、农业科技人员等开展黑土地保护相关技术服务。

第四款：国家支持开展黑土地保护国际合作与交流。

本模块按四款分别建模：第1款四项任务合取；第2款技术培训与指导服务两项合取；第3款鼓励主体开展相关技术服务两项合取；第4款国际合作与交流两项合取。
本模块不认定立法缺陷；科技支撑、培训指导、技术服务及国际合作的认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.BlackSoil.ScienceAndTechnologySupport

open CnLaw CnLaw.Organization

@[legal_model] structure Paragraph1Facts where
  /-- 国家采取措施加强黑土地保护的科技支撑能力建设。 -/
  takesMeasuresToStrengthenScienceAndTechnologySupportCapacity : FactStatus
  /-- 将黑土地保护、治理、修复和利用的科技创新作为重点支持领域。 -/
  treatsTechnologicalInnovationInProtectionGovernanceRestorationAndUtilizationAsKeySupportField : FactStatus
  /-- 鼓励高等学校、科研机构和农业技术推广机构等协同开展科技攻关。 -/
  encouragesUniversitiesResearchInstitutionsAndAgriculturalTechnologyExtensionInstitutionsToCarryOutCollaborativeBreakthroughs : FactStatus
  /-- 县级以上人民政府鼓励和支持水土保持、防风固沙、土壤改良、地力培肥、生态保护等科学研究和科研成果推广应用。 -/
  countyLevelAndAboveGovernmentsEncourageAndSupportScientificResearchAndApplicationOfResults : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11Paragraph1 :
    LegalModel (Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 11 "1"
       "国家采取措施加强黑土地保护的科技支撑能力建设，将黑土地保护、治理、修复和利用的科技创新作为重点支持领域；鼓励高等学校、科研机构和农业技术推广机构等协同开展科技攻关。县级以上人民政府应当鼓励和支持水土保持、防风固沙、土壤改良、地力培肥、生态保护等科学研究和科研成果推广应用。"
     methods := [.literal]
     conclusion := "第11条第1款四项任务全部成立的，第1款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第11条第1款四项任务：科技支撑能力、重点支持领域、协同科技攻关及科研成果推广应用的认定由外部事实或有权解释核定；“高等学校、科研机构和农业技术推广机构等”为不穷尽列举。"
     externalFacts := ["是否采取措施加强科技支撑能力建设", "是否将科技创新作为重点支持领域", "是否鼓励高等学校、科研机构和农业技术推广机构等协同开展科技攻关", "县级以上人民政府是否鼓励和支持水土保持、防风固沙、土壤改良、地力培肥、生态保护等科学研究和科研成果推广应用"] },
   fun f =>
     (f.takesMeasuresToStrengthenScienceAndTechnologySupportCapacity.and
        f.treatsTechnologicalInnovationInProtectionGovernanceRestorationAndUtilizationAsKeySupportField).and
        (f.encouragesUniversitiesResearchInstitutionsAndAgriculturalTechnologyExtensionInstitutionsToCarryOutCollaborativeBreakthroughs.and
          f.countyLevelAndAboveGovernmentsEncourageAndSupportScientificResearchAndApplicationOfResults)⟩

theorem art11_paragraph1_iff (f : Paragraph1Facts) :
    art11Paragraph1.expected f = .established ↔
      (f.takesMeasuresToStrengthenScienceAndTechnologySupportCapacity = .established ∧
        f.treatsTechnologicalInnovationInProtectionGovernanceRestorationAndUtilizationAsKeySupportField = .established ∧
        f.encouragesUniversitiesResearchInstitutionsAndAgriculturalTechnologyExtensionInstitutionsToCarryOutCollaborativeBreakthroughs = .established ∧
        f.countyLevelAndAboveGovernmentsEncourageAndSupportScientificResearchAndApplicationOfResults = .established) := by
  unfold art11Paragraph1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art11_paragraph1_negated_iff (f : Paragraph1Facts) :
    art11Paragraph1.expected f = .negated ↔
      (f.takesMeasuresToStrengthenScienceAndTechnologySupportCapacity = .negated ∨
        f.treatsTechnologicalInnovationInProtectionGovernanceRestorationAndUtilizationAsKeySupportField = .negated ∨
        f.encouragesUniversitiesResearchInstitutionsAndAgriculturalTechnologyExtensionInstitutionsToCarryOutCollaborativeBreakthroughs = .negated ∨
        f.countyLevelAndAboveGovernmentsEncourageAndSupportScientificResearchAndApplicationOfResults = .negated) := by
  unfold art11Paragraph1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art11_paragraph1_edges :
    art11Paragraph1.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art11Paragraph1.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art11Paragraph1.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art11Paragraph1.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art11Paragraph1.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art11Paragraph1.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph2Facts where
  /-- 对农业生产经营者保护黑土地进行技术培训。 -/
  providesTechnicalTrainingToAgriculturalOperators : FactStatus
  /-- 对农业生产经营者保护黑土地提供指导服务。 -/
  providesGuidanceServicesToAgriculturalOperators : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11Paragraph2 :
    LegalModel (Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 11 "2"
       "有关耕地质量监测保护和农业技术推广机构应当对农业生产经营者保护黑土地进行技术培训、提供指导服务。"
     methods := [.literal]
     conclusion := "提供技术培训 ∧ 提供指导服务 两项均成立 → 第11条第2款要求成立。"
     scopeNote := "只核第11条第2款技术培训与指导服务：有关耕地质量监测保护和农业技术推广机构职责由外部事实或有权解释核定；机构类型不另作主体门控。"
     externalFacts := ["是否对农业生产经营者保护黑土地进行技术培训", "是否提供指导服务"] },
   fun f =>
     f.providesTechnicalTrainingToAgriculturalOperators.and
       f.providesGuidanceServicesToAgriculturalOperators⟩

theorem art11_paragraph2_iff (f : Paragraph2Facts) :
    art11Paragraph2.expected f = .established ↔
      (f.providesTechnicalTrainingToAgriculturalOperators = .established ∧
        f.providesGuidanceServicesToAgriculturalOperators = .established) := by
  unfold art11Paragraph2
  simp only [FactStatus.and_eq_established_iff]

theorem art11_paragraph2_negated_iff (f : Paragraph2Facts) :
    art11Paragraph2.expected f = .negated ↔
      (f.providesTechnicalTrainingToAgriculturalOperators = .negated ∨
        f.providesGuidanceServicesToAgriculturalOperators = .negated) := by
  unfold art11Paragraph2
  simp only [FactStatus.and_eq_negated_iff]

theorem art11_paragraph2_edges :
    art11Paragraph2.expected ⟨.established, .established⟩ = .established ∧
    art11Paragraph2.expected ⟨.negated, .established⟩ = .negated ∧
    art11Paragraph2.expected ⟨.established, .negated⟩ = .negated ∧
    art11Paragraph2.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph3Facts where
  /-- 国家鼓励企业、高等学校、职业学校、科研机构、科学技术社会团体、农民专业合作社、农业社会化服务组织、农业科技人员等开展技术服务。 -/
  encouragesEnterprisesSchoolsResearchInstitutionsSocietiesCooperativesAndTechniciansToCarryOutServices : FactStatus
  /-- 所开展的技术服务与黑土地保护相关。 -/
  technicalServicesAreRelatedToBlackSoilProtection : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11Paragraph3 :
    LegalModel (Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 11 "3"
       "国家鼓励企业、高等学校、职业学校、科研机构、科学技术社会团体、农民专业合作社、农业社会化服务组织、农业科技人员等开展黑土地保护相关技术服务。"
     methods := [.literal]
     conclusion := "鼓励各类主体开展技术服务 ∧ 技术服务与黑土地保护相关 两项均成立 → 第11条第3款要求成立。"
     scopeNote := "只核第11条第3款鼓励开展黑土地保护相关技术服务：各类主体及鼓励性规范的认定由外部事实或有权解释核定；“企业、高等学校、职业学校、科研机构、科学技术社会团体、农民专业合作社、农业社会化服务组织、农业科技人员等”为不穷尽列举。"
     externalFacts := ["是否鼓励相关主体开展技术服务", "所开展的技术服务是否与黑土地保护相关"] },
   fun f =>
     f.encouragesEnterprisesSchoolsResearchInstitutionsSocietiesCooperativesAndTechniciansToCarryOutServices.and
       f.technicalServicesAreRelatedToBlackSoilProtection⟩

theorem art11_paragraph3_iff (f : Paragraph3Facts) :
    art11Paragraph3.expected f = .established ↔
      (f.encouragesEnterprisesSchoolsResearchInstitutionsSocietiesCooperativesAndTechniciansToCarryOutServices = .established ∧
        f.technicalServicesAreRelatedToBlackSoilProtection = .established) := by
  unfold art11Paragraph3
  simp only [FactStatus.and_eq_established_iff]

theorem art11_paragraph3_negated_iff (f : Paragraph3Facts) :
    art11Paragraph3.expected f = .negated ↔
      (f.encouragesEnterprisesSchoolsResearchInstitutionsSocietiesCooperativesAndTechniciansToCarryOutServices = .negated ∨
        f.technicalServicesAreRelatedToBlackSoilProtection = .negated) := by
  unfold art11Paragraph3
  simp only [FactStatus.and_eq_negated_iff]

theorem art11_paragraph3_edges :
    art11Paragraph3.expected ⟨.established, .established⟩ = .established ∧
    art11Paragraph3.expected ⟨.negated, .established⟩ = .negated ∧
    art11Paragraph3.expected ⟨.established, .negated⟩ = .negated ∧
    art11Paragraph3.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph4Facts where
  /-- 国家支持开展黑土地保护国际合作。 -/
  supportsInternationalCooperationInBlackSoilProtection : FactStatus
  /-- 国家支持开展黑土地保护国际交流。 -/
  supportsInternationalExchangeInBlackSoilProtection : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11Paragraph4 :
    LegalModel (Paragraph4Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 11 "4"
       "国家支持开展黑土地保护国际合作与交流。"
     methods := [.literal]
     conclusion := "支持国际合作 ∧ 支持国际交流 两项均成立 → 第11条第4款要求成立。"
     scopeNote := "只核第11条第4款国际合作与交流：合作交流形式及范围的认定由外部事实或有权解释核定。"
     externalFacts := ["是否支持开展黑土地保护国际合作", "是否支持开展黑土地保护国际交流"] },
   fun f =>
     f.supportsInternationalCooperationInBlackSoilProtection.and
       f.supportsInternationalExchangeInBlackSoilProtection⟩

theorem art11_paragraph4_iff (f : Paragraph4Facts) :
    art11Paragraph4.expected f = .established ↔
      (f.supportsInternationalCooperationInBlackSoilProtection = .established ∧
        f.supportsInternationalExchangeInBlackSoilProtection = .established) := by
  unfold art11Paragraph4
  simp only [FactStatus.and_eq_established_iff]

theorem art11_paragraph4_negated_iff (f : Paragraph4Facts) :
    art11Paragraph4.expected f = .negated ↔
      (f.supportsInternationalCooperationInBlackSoilProtection = .negated ∨
        f.supportsInternationalExchangeInBlackSoilProtection = .negated) := by
  unfold art11Paragraph4
  simp only [FactStatus.and_eq_negated_iff]

theorem art11_paragraph4_edges :
    art11Paragraph4.expected ⟨.established, .established⟩ = .established ∧
    art11Paragraph4.expected ⟨.negated, .established⟩ = .negated ∧
    art11Paragraph4.expected ⟨.established, .negated⟩ = .negated ∧
    art11Paragraph4.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art11Paragraph1.reading.source.provision.article.base,
        art11Paragraph1.reading.source.provision.paragraph),
     (art11Paragraph2.reading.source.provision.article.base,
        art11Paragraph2.reading.source.provision.paragraph),
     (art11Paragraph3.reading.source.provision.article.base,
        art11Paragraph3.reading.source.provision.paragraph),
     (art11Paragraph4.reading.source.provision.article.base,
        art11Paragraph4.reading.source.provision.paragraph)] =
      [(11, "1"), (11, "2"), (11, "3"), (11, "4")] := rfl

end CnLaw.Semantics.BlackSoil.ScienceAndTechnologySupport
