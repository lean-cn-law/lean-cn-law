import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第十八条：异常账户和可疑交易监测、跨机构统一监测系统与信息使用限制

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第十八条：

银行业金融机构、非银行支付机构应当对银行账户、支付账户及支付结算服务加强监测，建立完善符合电信网络诈骗活动特征的异常账户和可疑交易监测机制。

中国人民银行统筹建立跨银行业金融机构、非银行支付机构的反洗钱统一监测系统，会同国务院公安部门完善与电信网络诈骗犯罪资金流转特点相适应的反洗钱可疑交易报告制度。

对监测识别的异常账户和可疑交易，银行业金融机构、非银行支付机构应当根据风险情况，采取核实交易情况、重新核验身份、延迟支付结算、限制或者中止有关业务等必要的防范措施。

银行业金融机构、非银行支付机构依照第一款规定开展异常账户和可疑交易监测时，可以收集异常客户互联网协议地址、网卡地址、支付受理终端信息等必要的交易信息、设备位置信息。上述信息未经客户授权，不得用于反电信网络诈骗以外的其他用途。

前三款核对所列措施的落实情况。第四款分别核对收集许可、有无超出本款许可的收集、特定用途禁止和实际违反。
“异常账户和可疑交易监测机制”“跨机构反洗钱统一监测系统”“可疑交易报告制度”“必要的防范措施”“必要的交易信息、设备位置信息”“客户授权”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.BankMonitoring

open CnLaw CnLaw.Organization

/-! ## 一、第18条第一款：银行账户、支付账户及支付结算服务监测 -/

@[legal_model] structure MonitoringSystemFacts where
  /-- 银行业金融机构、非银行支付机构。 -/
  isBankOrNonBankPaymentInstitution : FactStatus
  /-- 对银行账户、支付账户及支付结算服务加强监测。 -/
  strengthensMonitoring : FactStatus
  /-- 建立完善符合电信网络诈骗活动特征的异常账户和可疑交易监测机制。 -/
  establishesMonitoringMechanism : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18MonitoringSystem :
    LegalModel (MonitoringSystemFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 18 "1"
       "银行业金融机构、非银行支付机构应当对银行账户、支付账户及支付结算服务加强监测，建立完善符合电信网络诈骗活动特征的异常账户和可疑交易监测机制。"
     methods := [.literal]
     conclusion := "属于银行业金融机构或非银行支付机构 ∧ 对银行账户、支付账户及支付结算服务加强监测 ∧ 建立完善异常账户和可疑交易监测机制的，第18条第一款所列履行事实成立。否定结果不能单独说明有无义务。"
     scopeNote := "只核第18条第一款银行账户监测的三要件：“异常账户和可疑交易监测机制”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否银行业金融机构、非银行支付机构，是否对银行账户、支付账户及支付结算服务加强监测，是否建立完善异常账户和可疑交易监测机制。"] },
   fun f =>
     (f.isBankOrNonBankPaymentInstitution.and f.strengthensMonitoring).and
       f.establishesMonitoringMechanism⟩

theorem art18_monitoring_system_iff (f : MonitoringSystemFacts) :
    art18MonitoringSystem.expected f = .established ↔
      (f.isBankOrNonBankPaymentInstitution = .established ∧
        f.strengthensMonitoring = .established ∧
        f.establishesMonitoringMechanism = .established) := by
  unfold art18MonitoringSystem
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art18_monitoring_system_negated_iff (f : MonitoringSystemFacts) :
    art18MonitoringSystem.expected f = .negated ↔
      (f.isBankOrNonBankPaymentInstitution = .negated ∨
        f.strengthensMonitoring = .negated ∨
        f.establishesMonitoringMechanism = .negated) := by
  unfold art18MonitoringSystem
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art18_monitoring_system_edges :
    art18MonitoringSystem.expected ⟨.established, .established, .established⟩ = .established ∧
    art18MonitoringSystem.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art18MonitoringSystem.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art18MonitoringSystem.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art18MonitoringSystem.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第18条第二款：跨机构反洗钱统一监测系统 -/

@[legal_model] structure UnifiedSystemFacts where
  /-- 中国人民银行统筹。 -/
  pbocCoordinates : FactStatus
  /-- 建立跨银行业金融机构、非银行支付机构的反洗钱统一监测系统。 -/
  establishesUnifiedMonitoringSystem : FactStatus
  /-- 会同国务院公安部门完善与资金流转特点相适应的反洗钱可疑交易报告制度。 -/
  improvesSuspiciousTransactionReportingSystem : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18UnifiedSystem :
    LegalModel (UnifiedSystemFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 18 "2"
       "中国人民银行统筹建立跨银行业金融机构、非银行支付机构的反洗钱统一监测系统，会同国务院公安部门完善与电信网络诈骗犯罪资金流转特点相适应的反洗钱可疑交易报告制度。"
     methods := [.literal]
     conclusion := "中国人民银行统筹 ∧ 建立跨机构反洗钱统一监测系统 ∧ 会同国务院公安部门完善反洗钱可疑交易报告制度的，第18条第二款所列履行事实成立。否定结果不能单独说明有无义务。"
     scopeNote := "只核第18条第二款统一监测系统的三要件：“跨银行业金融机构、非银行支付机构”“资金流转特点相适应”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否中国人民银行统筹，是否建立跨银行业金融机构、非银行支付机构的反洗钱统一监测系统，是否会同国务院公安部门完善反洗钱可疑交易报告制度。"] },
   fun f =>
     (f.pbocCoordinates.and f.establishesUnifiedMonitoringSystem).and
       f.improvesSuspiciousTransactionReportingSystem⟩

theorem art18_unified_system_iff (f : UnifiedSystemFacts) :
    art18UnifiedSystem.expected f = .established ↔
      (f.pbocCoordinates = .established ∧
        f.establishesUnifiedMonitoringSystem = .established ∧
        f.improvesSuspiciousTransactionReportingSystem = .established) := by
  unfold art18UnifiedSystem
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art18_unified_system_negated_iff (f : UnifiedSystemFacts) :
    art18UnifiedSystem.expected f = .negated ↔
      (f.pbocCoordinates = .negated ∨
        f.establishesUnifiedMonitoringSystem = .negated ∨
        f.improvesSuspiciousTransactionReportingSystem = .negated) := by
  unfold art18UnifiedSystem
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art18_unified_system_edges :
    art18UnifiedSystem.expected ⟨.established, .established, .established⟩ = .established ∧
    art18UnifiedSystem.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art18UnifiedSystem.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art18UnifiedSystem.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art18UnifiedSystem.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 三、第18条第三款：按风险采取必要防范措施 -/

@[legal_model] structure PreventiveMeasuresFacts where
  /-- 银行业金融机构、非银行支付机构。 -/
  isBankOrNonBankPaymentInstitution : FactStatus
  /-- 监测识别的异常账户和可疑交易。 -/
  identifiesAbnormalAccountsOrSuspiciousTransactions : FactStatus
  /-- 根据风险情况采取核实交易情况、重新核验身份、延迟支付结算、限制或者中止有关业务等必要的防范措施。 -/
  takesNecessaryPreventiveMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18PreventiveMeasures :
    LegalModel (PreventiveMeasuresFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 18 "3"
       "对监测识别的异常账户和可疑交易，银行业金融机构、非银行支付机构应当根据风险情况，采取核实交易情况、重新核验身份、延迟支付结算、限制或者中止有关业务等必要的防范措施。"
     methods := [.literal]
     conclusion := "属于银行业金融机构或非银行支付机构 ∧ 监测识别的异常账户和可疑交易 ∧ 根据风险情况采取必要防范措施的，第18条第三款所列履行事实成立。否定结果不能单独说明有无义务。"
     scopeNote := "只核第18条第三款风险防范措施的三要件：“根据风险情况”“核实交易情况、重新核验身份、延迟支付结算、限制或者中止有关业务等必要的防范措施”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否银行业金融机构、非银行支付机构，是否监测识别的异常账户和可疑交易，是否根据风险情况采取必要的防范措施。"] },
   fun f =>
     (f.isBankOrNonBankPaymentInstitution.and
        f.identifiesAbnormalAccountsOrSuspiciousTransactions).and
       f.takesNecessaryPreventiveMeasures⟩

theorem art18_preventive_measures_iff (f : PreventiveMeasuresFacts) :
    art18PreventiveMeasures.expected f = .established ↔
      (f.isBankOrNonBankPaymentInstitution = .established ∧
        f.identifiesAbnormalAccountsOrSuspiciousTransactions = .established ∧
        f.takesNecessaryPreventiveMeasures = .established) := by
  unfold art18PreventiveMeasures
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art18_preventive_measures_negated_iff (f : PreventiveMeasuresFacts) :
    art18PreventiveMeasures.expected f = .negated ↔
      (f.isBankOrNonBankPaymentInstitution = .negated ∨
        f.identifiesAbnormalAccountsOrSuspiciousTransactions = .negated ∨
        f.takesNecessaryPreventiveMeasures = .negated) := by
  unfold art18PreventiveMeasures
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art18_preventive_measures_edges :
    art18PreventiveMeasures.expected ⟨.established, .established, .established⟩ = .established ∧
    art18PreventiveMeasures.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art18PreventiveMeasures.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art18PreventiveMeasures.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art18PreventiveMeasures.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 四、第18条第四款前句的采集许可和实际采集 -/

@[legal_model] structure CollectionFacts where
  /-- 银行业金融机构或非银行支付机构。 -/
  isBankOrNonBankPaymentInstitution : FactStatus
  /-- 依第一款正在开展异常账户和可疑交易监测。 -/
  monitorsUnderParagraphOne : FactStatus
  /-- 拟收集的信息属于本款所列必要的交易信息或设备位置信息，包括符合条件的异常客户互联网协议地址等。 -/
  necessaryTransactionOrDeviceLocationInfo : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18CollectionPermission :
    LegalModel (CollectionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 18 "4"
       "银行业金融机构、非银行支付机构依照第一款规定开展异常账户和可疑交易监测时，可以收集异常客户互联网协议地址、网卡地址、支付受理终端信息等必要的交易信息、设备位置信息。上述信息未经客户授权，不得用于反电信网络诈骗以外的其他用途。"
     methods := [.literal]
     conclusion := "所列机构依第一款开展监测时，可以收集本款所指的必要信息。"
     scopeNote := "未收集不影响许可。否定仅排除本款的许可依据。"
     supporting := [{ source := art18MonitoringSystem.reading.source, role := .relatedProvision,
                      scopeNote := "第四款前句引用第一款的监测活动。实际开展该活动须另行核定。" }]
     externalFacts := ["机构身份、正在进行的监测和信息的种类及必要性。"] },
   fun f => f.isBankOrNonBankPaymentInstitution.and (f.monitorsUnderParagraphOne.and f.necessaryTransactionOrDeviceLocationInfo)⟩

theorem art18_collection_permission_iff (f : CollectionFacts) :
    art18CollectionPermission.expected f = .established ↔
      f.isBankOrNonBankPaymentInstitution = .established ∧
      (f.monitorsUnderParagraphOne = .established ∧ f.necessaryTransactionOrDeviceLocationInfo = .established) := by
  unfold art18CollectionPermission
  simp only [FactStatus.and_eq_established_iff]

theorem art18_collection_permission_negated_iff (f : CollectionFacts) :
    art18CollectionPermission.expected f = .negated ↔
      f.isBankOrNonBankPaymentInstitution = .negated ∨
      (f.monitorsUnderParagraphOne = .negated ∨ f.necessaryTransactionOrDeviceLocationInfo = .negated) := by
  unfold art18CollectionPermission
  simp only [FactStatus.and_eq_negated_iff]

theorem art18_collection_permission_edges :
    art18CollectionPermission.expected ⟨.established, .established, .established⟩ = .established ∧
    art18CollectionPermission.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art18CollectionPermission.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art18CollectionPermission.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art18CollectionPermission.expected ⟨.established, .established, .undetermined⟩ = .undetermined ∧
    art18CollectionPermission.expected ⟨.established, .undetermined, .established⟩ = .undetermined ∧
    art18CollectionPermission.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art18CollectionPermission.expected ⟨.negated, .undetermined, .undetermined⟩ = .negated := by decide

@[legal_model] structure CollectionEvent where
  /-- 同一次收集的条件。 -/
  conditions : CollectionFacts
  /-- 实际收集了该信息。 -/
  collected : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18CollectionBeyondPermission :
    LegalModel (CollectionEvent → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 18 "4"
       "银行业金融机构、非银行支付机构依照第一款规定开展异常账户和可疑交易监测时，可以收集异常客户互联网协议地址、网卡地址、支付受理终端信息等必要的交易信息、设备位置信息。上述信息未经客户授权，不得用于反电信网络诈骗以外的其他用途。"
     methods := [.literal]
     conclusion := "已实际收集且本款许可条件被排除，才肯定该次收集超出本款许可。"
     scopeNote := "只核验第四款前句能否支持该次收集，不判断其他依据。未收集时，本项为否定。"
     externalFacts := ["收集条件及实际收集事实。"] },
   fun f => f.collected.and ((art18CollectionPermission.expected f.conditions).not)⟩

theorem art18_collection_beyond_permission_iff (f : CollectionEvent) :
    art18CollectionBeyondPermission.expected f = .established ↔
      f.collected = .established ∧
      art18CollectionPermission.expected f.conditions = .negated := by
  unfold art18CollectionBeyondPermission
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art18_collection_beyond_permission_negated_iff (f : CollectionEvent) :
    art18CollectionBeyondPermission.expected f = .negated ↔
      f.collected = .negated ∨
      art18CollectionPermission.expected f.conditions = .established := by
  unfold art18CollectionBeyondPermission
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art18_collection_beyond_permission_edges :
    art18CollectionBeyondPermission.expected ⟨⟨.established, .established, .established⟩, .negated⟩ = .negated ∧
    art18CollectionBeyondPermission.expected ⟨⟨.established, .established, .established⟩, .established⟩ = .negated ∧
    art18CollectionBeyondPermission.expected ⟨⟨.established, .established, .negated⟩, .established⟩ = .established ∧
    art18CollectionBeyondPermission.expected ⟨⟨.established, .established, .undetermined⟩, .established⟩ = .undetermined ∧
    art18CollectionBeyondPermission.expected ⟨⟨.negated, .established, .established⟩, .established⟩ = .established ∧
    art18CollectionBeyondPermission.expected ⟨⟨.established, .negated, .established⟩, .established⟩ = .established ∧
    art18CollectionBeyondPermission.expected ⟨⟨.established, .negated, .established⟩, .undetermined⟩ = .undetermined ∧
    art18CollectionBeyondPermission.expected ⟨⟨.undetermined, .undetermined, .undetermined⟩, .negated⟩ = .negated := by decide

/-! ## 五、第18条第四款后句的特定用途禁止和实际违反 -/

@[legal_model] structure UseFacts where
  /-- 按来源和信息种类查明属于本款所称的上述信息。 -/
  isInformationDescribedInParagraphFour : FactStatus
  /-- 该项用途超出反电信网络诈骗目的。 -/
  purposeOutsideAntiTelecomFraud : FactStatus
  /-- 客户已就该项用途作出有效授权。 -/
  customerAuthorizedThisUse : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18UseProhibition :
    LegalModel (UseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 18 "4"
       "银行业金融机构、非银行支付机构依照第一款规定开展异常账户和可疑交易监测时，可以收集异常客户互联网协议地址、网卡地址、支付受理终端信息等必要的交易信息、设备位置信息。上述信息未经客户授权，不得用于反电信网络诈骗以外的其他用途。"
     methods := [.literal]
     conclusion := "对第四款所述信息，未经客户授权，禁止用于反电信网络诈骗以外的目的。"
     scopeNote := "以同一项拟议或实际用途为单位。客户授权只排除这一特定禁止。授权待核与明确未授权分开。"
     externalFacts := ["信息来源和种类、具体用途、客户对此用途的授权。"] },
   fun f => f.isInformationDescribedInParagraphFour.and (f.purposeOutsideAntiTelecomFraud.and (f.customerAuthorizedThisUse.not))⟩

theorem art18_use_prohibition_iff (f : UseFacts) :
    art18UseProhibition.expected f = .established ↔
      f.isInformationDescribedInParagraphFour = .established ∧
      (f.purposeOutsideAntiTelecomFraud = .established ∧ f.customerAuthorizedThisUse = .negated) := by
  unfold art18UseProhibition
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art18_use_prohibition_negated_iff (f : UseFacts) :
    art18UseProhibition.expected f = .negated ↔
      f.isInformationDescribedInParagraphFour = .negated ∨
      (f.purposeOutsideAntiTelecomFraud = .negated ∨ f.customerAuthorizedThisUse = .established) := by
  unfold art18UseProhibition
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art18_use_prohibition_edges :
    art18UseProhibition.expected ⟨.established, .established, .negated⟩ = .established ∧
    art18UseProhibition.expected ⟨.established, .established, .undetermined⟩ = .undetermined ∧
    art18UseProhibition.expected ⟨.established, .established, .established⟩ = .negated ∧
    art18UseProhibition.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art18UseProhibition.expected ⟨.established, .negated, .undetermined⟩ = .negated ∧
    art18UseProhibition.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art18UseProhibition.expected ⟨.undetermined, .established, .negated⟩ = .undetermined ∧
    art18UseProhibition.expected ⟨.established, .undetermined, .negated⟩ = .undetermined := by decide

@[legal_model] structure UseEvent where
  /-- 同一信息和用途的条件。 -/
  conditions : UseFacts
  /-- 实际将该信息用于所核对的用途。 -/
  used : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18UseViolation :
    LegalModel (UseEvent → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 18 "4"
       "银行业金融机构、非银行支付机构依照第一款规定开展异常账户和可疑交易监测时，可以收集异常客户互联网协议地址、网卡地址、支付受理终端信息等必要的交易信息、设备位置信息。上述信息未经客户授权，不得用于反电信网络诈骗以外的其他用途。"
     methods := [.literal]
     conclusion := "本款禁止该项用途且已经实际使用时，肯定违反本款用途限制。"
     scopeNote := "未使用时不发生该项违反。否定不等于其他法律均许可。"
     externalFacts := ["所核用途及是否已实际使用。"] },
   fun f => (art18UseProhibition.expected f.conditions).and f.used⟩

theorem art18_use_violation_iff (f : UseEvent) :
    art18UseViolation.expected f = .established ↔
      art18UseProhibition.expected f.conditions = .established ∧
      f.used = .established := by
  unfold art18UseViolation
  simp only [FactStatus.and_eq_established_iff]

theorem art18_use_violation_negated_iff (f : UseEvent) :
    art18UseViolation.expected f = .negated ↔
      art18UseProhibition.expected f.conditions = .negated ∨
      f.used = .negated := by
  unfold art18UseViolation
  simp only [FactStatus.and_eq_negated_iff]

theorem art18_use_violation_edges :
    art18UseViolation.expected ⟨⟨.established, .established, .negated⟩, .established⟩ = .established ∧
    art18UseViolation.expected ⟨⟨.established, .established, .negated⟩, .negated⟩ = .negated ∧
    art18UseViolation.expected ⟨⟨.established, .established, .negated⟩, .undetermined⟩ = .undetermined ∧
    art18UseViolation.expected ⟨⟨.established, .negated, .negated⟩, .established⟩ = .negated ∧
    art18UseViolation.expected ⟨⟨.established, .established, .undetermined⟩, .established⟩ = .undetermined ∧
    art18UseViolation.expected ⟨⟨.established, .established, .established⟩, .established⟩ = .negated ∧
    art18UseViolation.expected ⟨⟨.negated, .negated, .negated⟩, .negated⟩ = .negated ∧
    art18UseViolation.expected ⟨⟨.negated, .established, .undetermined⟩, .established⟩ = .negated ∧
    art18UseViolation.expected ⟨⟨.undetermined, .undetermined, .negated⟩, .negated⟩ = .negated := by decide

theorem art18_no_collection_or_use (c : CollectionFacts) (u : UseFacts) :
    art18CollectionBeyondPermission.expected ⟨c, .negated⟩ = .negated ∧
    art18UseViolation.expected ⟨u, .negated⟩ = .negated :=
  ⟨(art18_collection_beyond_permission_negated_iff _).mpr (.inl rfl),
   (art18_use_violation_negated_iff _).mpr (.inr rfl)⟩

theorem art18_authorized_excludes_this_prohibition (f : UseFacts)
    (h : f.customerAuthorizedThisUse = .established) :
    art18UseProhibition.expected f = .negated :=
  (art18_use_prohibition_negated_iff f).mpr (.inr (.inr h))

example :
    [art18MonitoringSystem.reading.source,
     art18UnifiedSystem.reading.source,
     art18PreventiveMeasures.reading.source,
     art18CollectionPermission.reading.source,
     art18CollectionBeyondPermission.reading.source,
     art18UseProhibition.reading.source,
     art18UseViolation.reading.source].map
      (fun r => (r.provision.article.base, r.provision.paragraph)) =
    [(18, "1"), (18, "2"), (18, "3"), (18, "4"), (18, "4"), (18, "4"), (18, "4")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.BankMonitoring
