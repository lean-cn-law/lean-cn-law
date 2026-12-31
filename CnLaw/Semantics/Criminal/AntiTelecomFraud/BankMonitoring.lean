import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第十八条：异常账户和可疑交易监测、跨机构统一监测系统与信息使用限制

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第十八条：

银行业金融机构、非银行支付机构应当对银行账户、支付账户及支付结算服务加强监测，建立完善符合电信网络诈骗活动特征的异常账户和可疑交易监测机制。

中国人民银行统筹建立跨银行业金融机构、非银行支付机构的反洗钱统一监测系统，会同国务院公安部门完善与电信网络诈骗犯罪资金流转特点相适应的反洗钱可疑交易报告制度。

对监测识别的异常账户和可疑交易，银行业金融机构、非银行支付机构应当根据风险情况，采取核实交易情况、重新核验身份、延迟支付结算、限制或者中止有关业务等必要的防范措施。

银行业金融机构、非银行支付机构依照第一款规定开展异常账户和可疑交易监测时，可以收集异常客户互联网协议地址、网卡地址、支付受理终端信息等必要的交易信息、设备位置信息。上述信息未经客户授权，不得用于反电信网络诈骗以外的其他用途。

本模块按款核验第18条四组要件：机构账户监测机制、人民银行统一监测系统、风险防范措施、信息收集与用途限制。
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
     conclusion := "属于银行业金融机构或非银行支付机构 ∧ 对银行账户、支付账户及支付结算服务加强监测 ∧ 建立完善异常账户和可疑交易监测机制的，第18条第一款要求成立；三要件之一不成立的不成立。"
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
     conclusion := "中国人民银行统筹 ∧ 建立跨机构反洗钱统一监测系统 ∧ 会同国务院公安部门完善反洗钱可疑交易报告制度的，第18条第二款要求成立；三要件之一不成立的不成立。"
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
     conclusion := "属于银行业金融机构或非银行支付机构 ∧ 监测识别的异常账户和可疑交易 ∧ 根据风险情况采取必要防范措施的，第18条第三款要求成立；三要件之一不成立的不成立。"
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

/-! ## 四、第18条第四款：信息收集与用途限制 -/

@[legal_model] structure InformationUseFacts where
  /-- 银行业金融机构、非银行支付机构。 -/
  isBankOrNonBankPaymentInstitution : FactStatus
  /-- 依照第一款规定收集必要的交易信息、设备位置信息。 -/
  collectsNecessaryInformation : FactStatus
  /-- 未经客户授权，不得用于反电信网络诈骗以外的其他用途。 -/
  doesNotUseForOtherPurposesWithoutAuthorization : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18InformationUse :
    LegalModel (InformationUseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 18 "4"
       "银行业金融机构、非银行支付机构依照第一款规定开展异常账户和可疑交易监测时，可以收集异常客户互联网协议地址、网卡地址、支付受理终端信息等必要的交易信息、设备位置信息。上述信息未经客户授权，不得用于反电信网络诈骗以外的其他用途。"
     methods := [.literal]
     conclusion := "属于银行业金融机构或非银行支付机构 ∧ 依照第一款收集必要的交易信息、设备位置信息 ∧ 未经客户授权不得用于反电信网络诈骗以外其他用途的，第18条第四款限制要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第18条第四款信息收集与用途限制的三要件：“必要的交易信息、设备位置信息”“客户授权”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否银行业金融机构、非银行支付机构，是否依照第一款规定收集必要的交易信息、设备位置信息，未经客户授权是否不用于反电信网络诈骗以外的其他用途。"] },
   fun f =>
     (f.isBankOrNonBankPaymentInstitution.and f.collectsNecessaryInformation).and
       f.doesNotUseForOtherPurposesWithoutAuthorization⟩

theorem art18_information_use_iff (f : InformationUseFacts) :
    art18InformationUse.expected f = .established ↔
      (f.isBankOrNonBankPaymentInstitution = .established ∧
        f.collectsNecessaryInformation = .established ∧
        f.doesNotUseForOtherPurposesWithoutAuthorization = .established) := by
  unfold art18InformationUse
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art18_information_use_negated_iff (f : InformationUseFacts) :
    art18InformationUse.expected f = .negated ↔
      (f.isBankOrNonBankPaymentInstitution = .negated ∨
        f.collectsNecessaryInformation = .negated ∨
        f.doesNotUseForOtherPurposesWithoutAuthorization = .negated) := by
  unfold art18InformationUse
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art18_information_use_edges :
    art18InformationUse.expected ⟨.established, .established, .established⟩ = .established ∧
    art18InformationUse.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art18InformationUse.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art18InformationUse.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art18InformationUse.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art18MonitoringSystem.reading.source.provision.article.base,
        art18MonitoringSystem.reading.source.provision.paragraph),
      (art18UnifiedSystem.reading.source.provision.article.base,
        art18UnifiedSystem.reading.source.provision.paragraph),
      (art18PreventiveMeasures.reading.source.provision.article.base,
        art18PreventiveMeasures.reading.source.provision.paragraph),
      (art18InformationUse.reading.source.provision.article.base,
        art18InformationUse.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(18, "1"), (18, "2"), (18, "3"), (18, "4")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.BankMonitoring
