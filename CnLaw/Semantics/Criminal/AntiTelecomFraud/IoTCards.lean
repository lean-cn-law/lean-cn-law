import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第十二条：物联网卡风险评估、登记、转售信息传送与监测处置

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第十二条：

电信业务经营者建立物联网卡用户风险评估制度，评估未通过的，不得向其销售物联网卡；严格登记物联网卡用户身份信息；采取有效技术措施限定物联网卡开通功能、使用场景和适用设备。

单位用户从电信业务经营者购买物联网卡再将载有物联网卡的设备销售给其他用户的，应当核验和登记用户身份信息，并将销量、存量及用户实名信息传送给号码归属的电信业务经营者。

电信业务经营者对物联网卡的使用建立监测预警机制。对存在异常使用情形的，应当采取暂停服务、重新核验身份和使用场景或者其他合同约定的处置措施。

本模块核验第12条的三组要件：
风险评估与登记控制：电信业务经营者 ∧ 建立风险评估制度 ∧ 评估未通过不得销售 ∧ 严格登记身份信息 ∧ 采取技术措施限定开通功能、使用场景和适用设备 → 第12条第一款要求成立；
单位用户转售：单位用户 ∧ 购买物联网卡再销售载有物联网卡的设备 ∧ 核验和登记用户身份信息 ∧ 传送销量、存量及用户实名信息给号码归属经营者 → 第12条第二款要求成立；
监测预警与处置：电信业务经营者 ∧ 建立监测预警机制 ∧ 存在异常使用情形 ∧ 采取暂停服务、重新核验或者其他合同约定处置措施 → 第12条第三款要求成立。
“风险评估制度”“评估未通过”“有效技术措施”“异常使用情形”“合同约定的处置措施”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.IoTCards

open CnLaw CnLaw.Organization

/-! ## 一、第12条第一款：风险评估制度与登记控制 -/

@[legal_model] structure IoTRiskAssessmentFacts where
  /-- 电信业务经营者。 -/
  isTelecomBusinessOperator : FactStatus
  /-- 建立物联网卡用户风险评估制度。 -/
  establishesRiskAssessmentSystem : FactStatus
  /-- 评估未通过的，不得向其销售物联网卡。 -/
  doesNotSellWhenAssessmentFailed : FactStatus
  /-- 严格登记物联网卡用户身份信息。 -/
  strictlyRegistersUserIdentity : FactStatus
  /-- 采取有效技术措施限定物联网卡开通功能、使用场景和适用设备。 -/
  adoptsTechnicalLimits : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art12IoTRiskAssessment :
    LegalModel (IoTRiskAssessmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 12 "1"
       "电信业务经营者建立物联网卡用户风险评估制度，评估未通过的，不得向其销售物联网卡；严格登记物联网卡用户身份信息；采取有效技术措施限定物联网卡开通功能、使用场景和适用设备。"
     methods := [.literal]
     conclusion := "电信业务经营者 ∧ 建立风险评估制度 ∧ 评估未通过不得销售 ∧ 严格登记身份信息 ∧ 采取技术措施限定功能、场景和设备的，第12条第一款要求成立；五要件之一不成立的不成立。"
     scopeNote := "只核第12条第一款物联网卡风险评估与控制的五要件：“风险评估制度”“评估未通过”“有效技术措施”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否电信业务经营者，是否建立风险评估制度，评估未通过时是否不销售物联网卡，是否严格登记身份信息，是否采取技术措施限定功能、场景和适用设备。"] },
   fun f =>
     ((((f.isTelecomBusinessOperator.and f.establishesRiskAssessmentSystem).and
        f.doesNotSellWhenAssessmentFailed).and
       f.strictlyRegistersUserIdentity).and f.adoptsTechnicalLimits)⟩

theorem art12_iot_risk_assessment_iff (f : IoTRiskAssessmentFacts) :
    art12IoTRiskAssessment.expected f = .established ↔
      (f.isTelecomBusinessOperator = .established ∧
        f.establishesRiskAssessmentSystem = .established ∧
        f.doesNotSellWhenAssessmentFailed = .established ∧
        f.strictlyRegistersUserIdentity = .established ∧
        f.adoptsTechnicalLimits = .established) := by
  unfold art12IoTRiskAssessment
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art12_iot_risk_assessment_negated_iff (f : IoTRiskAssessmentFacts) :
    art12IoTRiskAssessment.expected f = .negated ↔
      (f.isTelecomBusinessOperator = .negated ∨
        f.establishesRiskAssessmentSystem = .negated ∨
        f.doesNotSellWhenAssessmentFailed = .negated ∨
        f.strictlyRegistersUserIdentity = .negated ∨
        f.adoptsTechnicalLimits = .negated) := by
  unfold art12IoTRiskAssessment
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art12_iot_risk_assessment_edges :
    art12IoTRiskAssessment.expected
      ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art12IoTRiskAssessment.expected
      ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art12IoTRiskAssessment.expected
      ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art12IoTRiskAssessment.expected
      ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art12IoTRiskAssessment.expected
      ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art12IoTRiskAssessment.expected
      ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art12IoTRiskAssessment.expected
      ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第12条第二款：单位用户转售设备的信息核验与传送 -/

@[legal_model] structure IoTResaleFacts where
  /-- 单位用户。 -/
  isUnitUser : FactStatus
  /-- 购买物联网卡再将载有物联网卡的设备销售给其他用户。 -/
  purchasesAndResellsDevices : FactStatus
  /-- 核验和登记用户身份信息。 -/
  verifiesAndRegistersUserIdentity : FactStatus
  /-- 将销量、存量及用户实名信息传送给号码归属的电信业务经营者。 -/
  transmitsInfoToHomeOperator : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art12IoTResale :
    LegalModel (IoTResaleFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 12 "2"
       "单位用户从电信业务经营者购买物联网卡再将载有物联网卡的设备销售给其他用户的，应当核验和登记用户身份信息，并将销量、存量及用户实名信息传送给号码归属的电信业务经营者。"
     methods := [.literal]
     conclusion := "单位用户 ∧ 购买物联网卡再销售载有物联网卡的设备 ∧ 核验和登记用户身份信息 ∧ 传送销量、存量及用户实名信息给号码归属经营者的，第12条第二款要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第12条第二款转售信息传送的四要件：“号码归属的电信业务经营者”“销量、存量及用户实名信息”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否单位用户，是否购买物联网卡再销售载有物联网卡的设备，是否核验和登记用户身份信息，是否传送销量、存量及用户实名信息给号码归属经营者。"] },
   fun f =>
     ((f.isUnitUser.and f.purchasesAndResellsDevices).and
        f.verifiesAndRegistersUserIdentity).and f.transmitsInfoToHomeOperator⟩

theorem art12_iot_resale_iff (f : IoTResaleFacts) :
    art12IoTResale.expected f = .established ↔
      (f.isUnitUser = .established ∧
        f.purchasesAndResellsDevices = .established ∧
        f.verifiesAndRegistersUserIdentity = .established ∧
        f.transmitsInfoToHomeOperator = .established) := by
  unfold art12IoTResale
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art12_iot_resale_negated_iff (f : IoTResaleFacts) :
    art12IoTResale.expected f = .negated ↔
      (f.isUnitUser = .negated ∨
        f.purchasesAndResellsDevices = .negated ∨
        f.verifiesAndRegistersUserIdentity = .negated ∨
        f.transmitsInfoToHomeOperator = .negated) := by
  unfold art12IoTResale
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art12_iot_resale_edges :
    art12IoTResale.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art12IoTResale.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art12IoTResale.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art12IoTResale.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art12IoTResale.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art12IoTResale.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

/-! ## 三、第12条第三款：监测预警与异常使用处置 -/

@[legal_model] structure IoTMonitoringFacts where
  /-- 电信业务经营者。 -/
  isTelecomBusinessOperator : FactStatus
  /-- 建立监测预警机制。 -/
  establishesMonitoringAndEarlyWarningMechanism : FactStatus
  /-- 存在异常使用情形。 -/
  hasAbnormalUsage : FactStatus
  /-- 采取暂停服务、重新核验身份和使用场景或者其他合同约定的处置措施。 -/
  takesDisposalMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art12IoTMonitoring :
    LegalModel (IoTMonitoringFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 12 "3"
       "电信业务经营者对物联网卡的使用建立监测预警机制。对存在异常使用情形的，应当采取暂停服务、重新核验身份和使用场景或者其他合同约定的处置措施。"
     methods := [.literal]
     conclusion := "电信业务经营者 ∧ 建立监测预警机制 ∧ 存在异常使用情形 ∧ 采取暂停服务、重新核验或者其他合同约定处置措施的，第12条第三款要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第12条第三款监测处置的四要件：“监测预警机制”“异常使用情形”“合同约定的处置措施”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否电信业务经营者，是否建立监测预警机制，是否存在异常使用情形，是否采取暂停服务、重新核验或者其他合同约定处置措施。"] },
   fun f =>
     ((f.isTelecomBusinessOperator.and f.establishesMonitoringAndEarlyWarningMechanism).and
        f.hasAbnormalUsage).and f.takesDisposalMeasures⟩

theorem art12_iot_monitoring_iff (f : IoTMonitoringFacts) :
    art12IoTMonitoring.expected f = .established ↔
      (f.isTelecomBusinessOperator = .established ∧
        f.establishesMonitoringAndEarlyWarningMechanism = .established ∧
        f.hasAbnormalUsage = .established ∧
        f.takesDisposalMeasures = .established) := by
  unfold art12IoTMonitoring
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art12_iot_monitoring_negated_iff (f : IoTMonitoringFacts) :
    art12IoTMonitoring.expected f = .negated ↔
      (f.isTelecomBusinessOperator = .negated ∨
        f.establishesMonitoringAndEarlyWarningMechanism = .negated ∨
        f.hasAbnormalUsage = .negated ∨
        f.takesDisposalMeasures = .negated) := by
  unfold art12IoTMonitoring
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art12_iot_monitoring_edges :
    art12IoTMonitoring.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art12IoTMonitoring.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art12IoTMonitoring.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art12IoTMonitoring.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art12IoTMonitoring.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art12IoTMonitoring.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art12IoTRiskAssessment.reading.source.provision.article.base,
        art12IoTRiskAssessment.reading.source.provision.paragraph),
      (art12IoTResale.reading.source.provision.article.base,
        art12IoTResale.reading.source.provision.paragraph),
      (art12IoTMonitoring.reading.source.provision.article.base,
        art12IoTMonitoring.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(12, "1"), (12, "2"), (12, "3")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.IoTCards
