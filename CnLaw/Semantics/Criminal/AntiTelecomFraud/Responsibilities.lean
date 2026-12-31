import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第六条：各方职责与主体责任

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第六条：

国务院建立反电信网络诈骗工作机制，统筹协调打击治理工作。

地方各级人民政府组织领导本行政区域内反电信网络诈骗工作，确定反电信网络诈骗目标任务和工作机制，开展综合治理。

公安机关牵头负责反电信网络诈骗工作，金融、电信、网信、市场监管等有关部门依照职责履行监管主体责任，负责本行业领域反电信网络诈骗工作。

人民法院、人民检察院发挥审判、检察职能作用，依法防范、惩治电信网络诈骗活动。

电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者承担风险防控责任，建立反电信网络诈骗内部控制机制和安全责任制度，加强新业务涉诈风险安全评估。

本模块按款核验第6条五组职责要件：国务院工作机制、地方各级政府、公安机关牵头与有关部门监管、法院检察院职能、相关经营者主体责任。
“工作机制”“目标任务”“监管主体责任”“本行业领域”“风险防控责任”“内部控制机制和安全责任制度”“新业务涉诈风险安全评估”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.Responsibilities

open CnLaw CnLaw.Organization

/-! ## 一、第6条第一款：国务院工作机制 -/

@[legal_model] structure StateCouncilMechanismFacts where
  /-- 建立反电信网络诈骗工作机制。 -/
  establishesWorkingMechanism : FactStatus
  /-- 统筹协调打击治理工作。 -/
  coordinatesCombatingAndGovernance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6StateCouncilMechanism :
    LegalModel (StateCouncilMechanismFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 6 "1"
       "国务院建立反电信网络诈骗工作机制，统筹协调打击治理工作。"
     methods := [.literal]
     conclusion := "建立反电信网络诈骗工作机制 ∧ 统筹协调打击治理工作的，第6条第一款要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第6条第一款国务院工作机制的二要件：“工作机制”“统筹协调打击治理”的认定由外部事实或有权解释核定。"
     externalFacts := ["国务院是否建立反电信网络诈骗工作机制，是否统筹协调打击治理工作。"] },
   fun f =>
     f.establishesWorkingMechanism.and f.coordinatesCombatingAndGovernance⟩

theorem art6_state_council_mechanism_iff (f : StateCouncilMechanismFacts) :
    art6StateCouncilMechanism.expected f = .established ↔
      (f.establishesWorkingMechanism = .established ∧
        f.coordinatesCombatingAndGovernance = .established) := by
  unfold art6StateCouncilMechanism
  simp only [FactStatus.and_eq_established_iff]

theorem art6_state_council_mechanism_negated_iff (f : StateCouncilMechanismFacts) :
    art6StateCouncilMechanism.expected f = .negated ↔
      (f.establishesWorkingMechanism = .negated ∨
        f.coordinatesCombatingAndGovernance = .negated) := by
  unfold art6StateCouncilMechanism
  simp only [FactStatus.and_eq_negated_iff]

theorem art6_state_council_mechanism_edges :
    art6StateCouncilMechanism.expected ⟨.established, .established⟩ = .established ∧
    art6StateCouncilMechanism.expected ⟨.negated, .established⟩ = .negated ∧
    art6StateCouncilMechanism.expected ⟨.established, .negated⟩ = .negated ∧
    art6StateCouncilMechanism.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第6条第二款：地方各级人民政府 -/

@[legal_model] structure LocalGovernmentFacts where
  /-- 组织领导本行政区域内反电信网络诈骗工作。 -/
  leadsAndOrganizesLocalWork : FactStatus
  /-- 确定反电信网络诈骗目标任务和工作机制。 -/
  determinesObjectivesTasksAndMechanism : FactStatus
  /-- 开展综合治理。 -/
  conductsComprehensiveGovernance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6LocalGovernment :
    LegalModel (LocalGovernmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 6 "2"
       "地方各级人民政府组织领导本行政区域内反电信网络诈骗工作，确定反电信网络诈骗目标任务和工作机制，开展综合治理。"
     methods := [.literal]
     conclusion := "组织领导本行政区域内工作 ∧ 确定目标任务和工作机制 ∧ 开展综合治理的，第6条第二款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第6条第二款地方各级政府职责的三要件：“目标任务”“工作机制”“综合治理”的认定由外部事实或有权解释核定。"
     externalFacts := ["地方各级人民政府是否组织领导本行政区域内反电信网络诈骗工作，是否确定目标任务和工作机制，是否开展综合治理。"] },
   fun f =>
     (f.leadsAndOrganizesLocalWork.and f.determinesObjectivesTasksAndMechanism).and
       f.conductsComprehensiveGovernance⟩

theorem art6_local_government_iff (f : LocalGovernmentFacts) :
    art6LocalGovernment.expected f = .established ↔
      (f.leadsAndOrganizesLocalWork = .established ∧
        f.determinesObjectivesTasksAndMechanism = .established ∧
        f.conductsComprehensiveGovernance = .established) := by
  unfold art6LocalGovernment
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art6_local_government_negated_iff (f : LocalGovernmentFacts) :
    art6LocalGovernment.expected f = .negated ↔
      (f.leadsAndOrganizesLocalWork = .negated ∨
        f.determinesObjectivesTasksAndMechanism = .negated ∨
        f.conductsComprehensiveGovernance = .negated) := by
  unfold art6LocalGovernment
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art6_local_government_edges :
    art6LocalGovernment.expected ⟨.established, .established, .established⟩ = .established ∧
    art6LocalGovernment.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art6LocalGovernment.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art6LocalGovernment.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art6LocalGovernment.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 三、第6条第三款：公安机关牵头与有关部门监管 -/

@[legal_model] structure PublicSecurityLeadFacts where
  /-- 公安机关牵头负责反电信网络诈骗工作。 -/
  ledByPublicSecurityOrgan : FactStatus
  /-- 金融、电信、网信、市场监管等有关部门依照职责履行监管主体责任。 -/
  departmentsPerformRegulatoryResponsibilities : FactStatus
  /-- 负责本行业领域反电信网络诈骗工作。 -/
  responsibleForIndustryWork : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6PublicSecurityLead :
    LegalModel (PublicSecurityLeadFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 6 "3"
       "公安机关牵头负责反电信网络诈骗工作，金融、电信、网信、市场监管等有关部门依照职责履行监管主体责任，负责本行业领域反电信网络诈骗工作。"
     methods := [.literal]
     conclusion := "公安机关牵头负责 ∧ 有关部门依照职责履行监管主体责任 ∧ 负责本行业领域工作的，第6条第三款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第6条第三款公安机关牵头与有关部门监管的三要件：“监管主体责任”“本行业领域”的认定由外部事实或有权解释核定。"
     externalFacts := ["公安机关是否牵头负责反电信网络诈骗工作，金融、电信、网信、市场监管等有关部门是否依照职责履行监管主体责任，是否负责本行业领域反电信网络诈骗工作。"] },
   fun f =>
     (f.ledByPublicSecurityOrgan.and f.departmentsPerformRegulatoryResponsibilities).and
       f.responsibleForIndustryWork⟩

theorem art6_public_security_lead_iff (f : PublicSecurityLeadFacts) :
    art6PublicSecurityLead.expected f = .established ↔
      (f.ledByPublicSecurityOrgan = .established ∧
        f.departmentsPerformRegulatoryResponsibilities = .established ∧
        f.responsibleForIndustryWork = .established) := by
  unfold art6PublicSecurityLead
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art6_public_security_lead_negated_iff (f : PublicSecurityLeadFacts) :
    art6PublicSecurityLead.expected f = .negated ↔
      (f.ledByPublicSecurityOrgan = .negated ∨
        f.departmentsPerformRegulatoryResponsibilities = .negated ∨
        f.responsibleForIndustryWork = .negated) := by
  unfold art6PublicSecurityLead
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art6_public_security_lead_edges :
    art6PublicSecurityLead.expected ⟨.established, .established, .established⟩ = .established ∧
    art6PublicSecurityLead.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art6PublicSecurityLead.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art6PublicSecurityLead.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art6PublicSecurityLead.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 四、第6条第四款：人民法院、人民检察院职能 -/

@[legal_model] structure CourtsAndProcuratoratesFacts where
  /-- 人民法院、人民检察院发挥审判、检察职能作用。 -/
  performJudicialAndProcuratorialFunctions : FactStatus
  /-- 依法防范、惩治电信网络诈骗活动。 -/
  preventAndPunishFraudAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6CourtsAndProcuratorates :
    LegalModel (CourtsAndProcuratoratesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 6 "4"
       "人民法院、人民检察院发挥审判、检察职能作用，依法防范、惩治电信网络诈骗活动。"
     methods := [.literal]
     conclusion := "人民法院、人民检察院发挥审判、检察职能作用 ∧ 依法防范、惩治电信网络诈骗活动的，第6条第四款要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第6条第四款司法职能的二要件：“发挥审判、检察职能作用”“依法防范、惩治”的认定由外部事实或有权解释核定。"
     externalFacts := ["人民法院、人民检察院是否发挥审判、检察职能作用，是否依法防范、惩治电信网络诈骗活动。"] },
   fun f =>
     f.performJudicialAndProcuratorialFunctions.and
       f.preventAndPunishFraudAccordingToLaw⟩

theorem art6_courts_and_procuratorates_iff (f : CourtsAndProcuratoratesFacts) :
    art6CourtsAndProcuratorates.expected f = .established ↔
      (f.performJudicialAndProcuratorialFunctions = .established ∧
        f.preventAndPunishFraudAccordingToLaw = .established) := by
  unfold art6CourtsAndProcuratorates
  simp only [FactStatus.and_eq_established_iff]

theorem art6_courts_and_procuratorates_negated_iff (f : CourtsAndProcuratoratesFacts) :
    art6CourtsAndProcuratorates.expected f = .negated ↔
      (f.performJudicialAndProcuratorialFunctions = .negated ∨
        f.preventAndPunishFraudAccordingToLaw = .negated) := by
  unfold art6CourtsAndProcuratorates
  simp only [FactStatus.and_eq_negated_iff]

theorem art6_courts_and_procuratorates_edges :
    art6CourtsAndProcuratorates.expected ⟨.established, .established⟩ = .established ∧
    art6CourtsAndProcuratorates.expected ⟨.negated, .established⟩ = .negated ∧
    art6CourtsAndProcuratorates.expected ⟨.established, .negated⟩ = .negated ∧
    art6CourtsAndProcuratorates.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 五、第6条第五款：相关经营者主体责任 -/

@[legal_model] structure BusinessOperatorResponsibilityFacts where
  /-- 电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者。 -/
  isRelevantBusinessOperator : FactStatus
  /-- 承担风险防控责任。 -/
  undertakesRiskPreventionAndControlResponsibility : FactStatus
  /-- 建立反电信网络诈骗内部控制机制和安全责任制度。 -/
  establishesInternalControlAndSafetyLiabilitySystems : FactStatus
  /-- 加强新业务涉诈风险安全评估。 -/
  strengthensNewBusinessRiskAssessment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6BusinessOperatorResponsibility :
    LegalModel (BusinessOperatorResponsibilityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 6 "5"
       "电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者承担风险防控责任，建立反电信网络诈骗内部控制机制和安全责任制度，加强新业务涉诈风险安全评估。"
     methods := [.literal]
     conclusion := "属于上述四类经营者 ∧ 承担风险防控责任 ∧ 建立内部控制机制和安全责任制度 ∧ 加强新业务涉诈风险安全评估的，第6条第五款要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第6条第五款经营者主体责任四要件：“风险防控责任”“内部控制机制和安全责任制度”“新业务涉诈风险安全评估”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者，是否承担风险防控责任，是否建立内部控制机制和安全责任制度，是否加强新业务涉诈风险安全评估。"] },
   fun f =>
     (((f.isRelevantBusinessOperator.and
         f.undertakesRiskPreventionAndControlResponsibility).and
        f.establishesInternalControlAndSafetyLiabilitySystems).and
       f.strengthensNewBusinessRiskAssessment)⟩

theorem art6_business_operator_responsibility_iff (f : BusinessOperatorResponsibilityFacts) :
    art6BusinessOperatorResponsibility.expected f = .established ↔
      (f.isRelevantBusinessOperator = .established ∧
        f.undertakesRiskPreventionAndControlResponsibility = .established ∧
        f.establishesInternalControlAndSafetyLiabilitySystems = .established ∧
        f.strengthensNewBusinessRiskAssessment = .established) := by
  unfold art6BusinessOperatorResponsibility
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art6_business_operator_responsibility_negated_iff
    (f : BusinessOperatorResponsibilityFacts) :
    art6BusinessOperatorResponsibility.expected f = .negated ↔
      (f.isRelevantBusinessOperator = .negated ∨
        f.undertakesRiskPreventionAndControlResponsibility = .negated ∨
        f.establishesInternalControlAndSafetyLiabilitySystems = .negated ∨
        f.strengthensNewBusinessRiskAssessment = .negated) := by
  unfold art6BusinessOperatorResponsibility
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art6_business_operator_responsibility_edges :
    art6BusinessOperatorResponsibility.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art6BusinessOperatorResponsibility.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art6BusinessOperatorResponsibility.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art6BusinessOperatorResponsibility.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art6BusinessOperatorResponsibility.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art6BusinessOperatorResponsibility.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art6StateCouncilMechanism.reading.source.provision.article.base,
        art6StateCouncilMechanism.reading.source.provision.paragraph),
      (art6LocalGovernment.reading.source.provision.article.base,
        art6LocalGovernment.reading.source.provision.paragraph),
      (art6PublicSecurityLead.reading.source.provision.article.base,
        art6PublicSecurityLead.reading.source.provision.paragraph),
      (art6CourtsAndProcuratorates.reading.source.provision.article.base,
        art6CourtsAndProcuratorates.reading.source.provision.paragraph),
      (art6BusinessOperatorResponsibility.reading.source.provision.article.base,
        art6BusinessOperatorResponsibility.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(6, "1"), (6, "2"), (6, "3"), (6, "4"), (6, "5")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.Responsibilities
