import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国黑土地保护法》第六条：黑土地保护工作领导与协调机制

现行《中华人民共和国黑土地保护法》（`cn_07_021`，2022-06-24 通过，2022-08-01 施行）第六条分三款：

第一款：国务院和四省区人民政府加强对黑土地保护工作的领导、组织、协调、监督管理，统筹制定黑土地保护政策。四省区人民政府对本行政区域内的黑土地数量、质量、生态环境负责。

第二款：县级以上地方人民政府应当建立农业农村、自然资源、水行政、发展改革、财政、生态环境等有关部门组成的黑土地保护协调机制，加强协调指导，明确工作责任，推动黑土地保护工作落实。

第三款：乡镇人民政府应当协助组织实施黑土地保护工作，向农业生产经营者推广适宜其所经营耕地的保护、治理、修复和利用措施，督促农业生产经营者履行黑土地保护义务。

本模块按三款分别建模：第1款加强领导统筹与四省区负责两项合取；第2款建立协调机制、加强协调指导、明确责任、推动落实四项合取；第3款协助组织实施、推广措施、督促履行三项合取。
本模块不认定立法缺陷；领导协调、责任落实及推广督促的认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.BlackSoil.GovernanceSystem

open CnLaw CnLaw.Organization

@[legal_model] structure Paragraph1Facts where
  /-- 国务院和四省区人民政府加强对黑土地保护工作的领导、组织、协调、监督管理，统筹制定黑土地保护政策。 -/
  strengthensLeadershipOrganizationCoordinationSupervisionAndOverallPolicy : FactStatus
  /-- 四省区人民政府对本行政区域内的黑土地数量、质量、生态环境负责。 -/
  fourProvincialGovernmentsResponsibleForQuantityQualityAndEcologicalEnvironment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6Paragraph1 :
    LegalModel (Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 6 "1"
       "国务院和四省区人民政府加强对黑土地保护工作的领导、组织、协调、监督管理，统筹制定黑土地保护政策。四省区人民政府对本行政区域内的黑土地数量、质量、生态环境负责。"
     methods := [.literal]
     conclusion := "加强领导组织协调监督并统筹政策 ∧ 四省区对本行政区域黑土地数量质量生态环境负责 → 第6条第1款要求成立。"
     scopeNote := "只核第6条第1款领导统筹与四省区负责：国务院和四省区人民政府职责及四省区责任的认定由外部事实或有权解释核定。"
     externalFacts := ["是否加强领导、组织、协调、监督管理并统筹制定政策", "四省区人民政府是否对本行政区域内黑土地数量、质量、生态环境负责"] },
   fun f =>
     f.strengthensLeadershipOrganizationCoordinationSupervisionAndOverallPolicy.and
       f.fourProvincialGovernmentsResponsibleForQuantityQualityAndEcologicalEnvironment⟩

theorem art6_paragraph1_iff (f : Paragraph1Facts) :
    art6Paragraph1.expected f = .established ↔
      (f.strengthensLeadershipOrganizationCoordinationSupervisionAndOverallPolicy = .established ∧
        f.fourProvincialGovernmentsResponsibleForQuantityQualityAndEcologicalEnvironment = .established) := by
  unfold art6Paragraph1
  simp only [FactStatus.and_eq_established_iff]

theorem art6_paragraph1_negated_iff (f : Paragraph1Facts) :
    art6Paragraph1.expected f = .negated ↔
      (f.strengthensLeadershipOrganizationCoordinationSupervisionAndOverallPolicy = .negated ∨
        f.fourProvincialGovernmentsResponsibleForQuantityQualityAndEcologicalEnvironment = .negated) := by
  unfold art6Paragraph1
  simp only [FactStatus.and_eq_negated_iff]

theorem art6_paragraph1_edges :
    art6Paragraph1.expected ⟨.established, .established⟩ = .established ∧
    art6Paragraph1.expected ⟨.negated, .established⟩ = .negated ∧
    art6Paragraph1.expected ⟨.established, .negated⟩ = .negated ∧
    art6Paragraph1.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph2Facts where
  /-- 建立农业农村、自然资源、水行政、发展改革、财政、生态环境等有关部门组成的黑土地保护协调机制。 -/
  establishesBlackSoilProtectionCoordinationMechanism : FactStatus
  /-- 加强协调指导。 -/
  strengthensCoordinationAndGuidance : FactStatus
  /-- 明确工作责任。 -/
  clarifiesWorkResponsibilities : FactStatus
  /-- 推动黑土地保护工作落实。 -/
  promotesImplementationOfWork : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6Paragraph2 :
    LegalModel (Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 6 "2"
       "县级以上地方人民政府应当建立农业农村、自然资源、水行政、发展改革、财政、生态环境等有关部门组成的黑土地保护协调机制，加强协调指导，明确工作责任，推动黑土地保护工作落实。"
     methods := [.literal]
     conclusion := "第6条第2款四项任务全部成立的，第2款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第6条第2款协调机制四项任务：协调机制构成、协调指导、工作责任及推动落实的认定由外部事实或有权解释核定；“等有关部门”为不穷尽列举。"
     externalFacts := ["是否建立黑土地保护协调机制", "是否加强协调指导", "是否明确工作责任", "是否推动黑土地保护工作落实"] },
   fun f =>
     (f.establishesBlackSoilProtectionCoordinationMechanism.and
        f.strengthensCoordinationAndGuidance).and
        (f.clarifiesWorkResponsibilities.and
          f.promotesImplementationOfWork)⟩

theorem art6_paragraph2_iff (f : Paragraph2Facts) :
    art6Paragraph2.expected f = .established ↔
      (f.establishesBlackSoilProtectionCoordinationMechanism = .established ∧
        f.strengthensCoordinationAndGuidance = .established ∧
        f.clarifiesWorkResponsibilities = .established ∧
        f.promotesImplementationOfWork = .established) := by
  unfold art6Paragraph2
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art6_paragraph2_negated_iff (f : Paragraph2Facts) :
    art6Paragraph2.expected f = .negated ↔
      (f.establishesBlackSoilProtectionCoordinationMechanism = .negated ∨
        f.strengthensCoordinationAndGuidance = .negated ∨
        f.clarifiesWorkResponsibilities = .negated ∨
        f.promotesImplementationOfWork = .negated) := by
  unfold art6Paragraph2
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art6_paragraph2_edges :
    art6Paragraph2.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art6Paragraph2.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art6Paragraph2.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art6Paragraph2.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art6Paragraph2.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art6Paragraph2.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph3Facts where
  /-- 乡镇人民政府协助组织实施黑土地保护工作。 -/
  townshipGovernmentsAssistInOrganizingAndImplementingBlackSoilProtectionWork : FactStatus
  /-- 向农业生产经营者推广适宜其所经营耕地的保护、治理、修复和利用措施。 -/
  promotesProtectionGovernanceRestorationAndUtilizationMeasuresSuitableForOperatedFarmland : FactStatus
  /-- 督促农业生产经营者履行黑土地保护义务。 -/
  urgesAgriculturalOperatorsToFulfillBlackSoilProtectionObligations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6Paragraph3 :
    LegalModel (Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 6 "3"
       "乡镇人民政府应当协助组织实施黑土地保护工作，向农业生产经营者推广适宜其所经营耕地的保护、治理、修复和利用措施，督促农业生产经营者履行黑土地保护义务。"
     methods := [.literal]
     conclusion := "第6条第3款三项任务全部成立的，第3款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第6条第3款乡镇人民政府三项任务：协助组织实施、推广适宜措施及督促履行义务的认定由外部事实或有权解释核定；乡镇人民政府为责任主体，不另作主体类型门控。"
     externalFacts := ["是否协助组织实施黑土地保护工作", "是否推广适宜其所经营耕地的保护、治理、修复和利用措施", "是否督促履行黑土地保护义务"] },
   fun f =>
     (f.townshipGovernmentsAssistInOrganizingAndImplementingBlackSoilProtectionWork.and
        f.promotesProtectionGovernanceRestorationAndUtilizationMeasuresSuitableForOperatedFarmland).and
        f.urgesAgriculturalOperatorsToFulfillBlackSoilProtectionObligations⟩

theorem art6_paragraph3_iff (f : Paragraph3Facts) :
    art6Paragraph3.expected f = .established ↔
      (f.townshipGovernmentsAssistInOrganizingAndImplementingBlackSoilProtectionWork = .established ∧
        f.promotesProtectionGovernanceRestorationAndUtilizationMeasuresSuitableForOperatedFarmland = .established ∧
        f.urgesAgriculturalOperatorsToFulfillBlackSoilProtectionObligations = .established) := by
  unfold art6Paragraph3
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art6_paragraph3_negated_iff (f : Paragraph3Facts) :
    art6Paragraph3.expected f = .negated ↔
      (f.townshipGovernmentsAssistInOrganizingAndImplementingBlackSoilProtectionWork = .negated ∨
        f.promotesProtectionGovernanceRestorationAndUtilizationMeasuresSuitableForOperatedFarmland = .negated ∨
        f.urgesAgriculturalOperatorsToFulfillBlackSoilProtectionObligations = .negated) := by
  unfold art6Paragraph3
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art6_paragraph3_edges :
    art6Paragraph3.expected ⟨.established, .established, .established⟩ = .established ∧
    art6Paragraph3.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art6Paragraph3.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art6Paragraph3.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art6Paragraph3.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art6Paragraph1.reading.source.provision.article.base,
        art6Paragraph1.reading.source.provision.paragraph),
     (art6Paragraph2.reading.source.provision.article.base,
        art6Paragraph2.reading.source.provision.paragraph),
     (art6Paragraph3.reading.source.provision.article.base,
        art6Paragraph3.reading.source.provision.paragraph)] =
      [(6, "1"), (6, "2"), (6, "3")] := rfl

end CnLaw.Semantics.BlackSoil.GovernanceSystem
