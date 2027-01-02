import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第十四条：非法设备、软件的禁止与识别阻断报告

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第十四条：

任何单位和个人不得非法制造、买卖、提供或者使用下列设备、软件：

（一）电话卡批量插入设备；

（二）具有改变主叫号码、虚拟拨号、互联网电话违规接入公用电信网络等功能的设备、软件；

（三）批量账号、网络地址自动切换系统，批量接收提供短信验证、语音验证的平台；

（四）其他用于实施电信网络诈骗等违法犯罪的设备、软件。

电信业务经营者、互联网服务提供者应当采取技术措施，及时识别、阻断前款规定的非法设备、软件接入网络，并向公安机关和相关行业主管部门报告。

本模块核验第14条的三组要件：
禁止行为：任何单位和个人 ∧ 非法制造、买卖、提供或者使用 ∧ 属于前款所列设备、软件之一 → 第14条第一款禁止要求成立；
四类设备软件范围：第14条第一款（一）至（四）任一成立 → 属于前款所列设备、软件；
识别阻断报告：电信业务经营者、互联网服务提供者 ∧ 采取技术措施及时识别、阻断接入网络 ∧ 向公安机关和相关行业主管部门报告 → 第14条第二款要求成立。
“电话卡批量插入设备”“改变主叫号码、虚拟拨号、互联网电话违规接入公用电信网络等功能”“批量账号、网络地址自动切换系统”“短信验证、语音验证的平台”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.IllegalDevices

open CnLaw CnLaw.Organization

/-! ## 一、第14条第一款：禁止非法制造、买卖、提供或者使用所列设备软件 -/

@[legal_model] structure ProhibitedConductFacts where
  /-- 任何单位和个人。 -/
  isUnitOrIndividual : FactStatus
  /-- 非法制造、买卖、提供或者使用。 -/
  illegallyManufacturesSellsProvidesOrUses : FactStatus
  /-- 属于第14条第一款所列设备、软件之一。 -/
  isProhibitedDeviceOrSoftware : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14ProhibitedConduct :
    LegalModel (ProhibitedConductFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 14 "1"
       "任何单位和个人不得非法制造、买卖、提供或者使用下列设备、软件："
     methods := [.literal]
     conclusion := "任何单位和个人 ∧ 非法制造、买卖、提供或者使用 ∧ 属于所列设备、软件之一的，第14条第一款禁止要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第14条第一款禁止行为的三要件：“任何单位和个人”“非法制造、买卖、提供或者使用”“下列设备、软件”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否任何单位和个人，是否非法制造、买卖、提供或者使用，是否属于第14条第一款所列设备、软件之一。"] },
   fun f =>
     (f.isUnitOrIndividual.and f.illegallyManufacturesSellsProvidesOrUses).and
       f.isProhibitedDeviceOrSoftware⟩

theorem art14_prohibited_conduct_iff (f : ProhibitedConductFacts) :
    art14ProhibitedConduct.expected f = .established ↔
      (f.isUnitOrIndividual = .established ∧
        f.illegallyManufacturesSellsProvidesOrUses = .established ∧
        f.isProhibitedDeviceOrSoftware = .established) := by
  unfold art14ProhibitedConduct
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art14_prohibited_conduct_negated_iff (f : ProhibitedConductFacts) :
    art14ProhibitedConduct.expected f = .negated ↔
      (f.isUnitOrIndividual = .negated ∨
        f.illegallyManufacturesSellsProvidesOrUses = .negated ∨
        f.isProhibitedDeviceOrSoftware = .negated) := by
  unfold art14ProhibitedConduct
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art14_prohibited_conduct_edges :
    art14ProhibitedConduct.expected ⟨.established, .established, .established⟩ = .established ∧
    art14ProhibitedConduct.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art14ProhibitedConduct.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art14ProhibitedConduct.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art14ProhibitedConduct.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第14条第一款（一）至（四）：设备软件范围 -/

@[legal_model] structure DeviceCategoriesFacts where
  /-- （一）电话卡批量插入设备。 -/
  category1BulkCardInsertionDevice : FactStatus
  /-- （二）具有改变主叫号码、虚拟拨号、互联网电话违规接入公用电信网络等功能的设备、软件。 -/
  category2CallerIdChangeVirtualDialOrIllegalAccess : FactStatus
  /-- （三）批量账号、网络地址自动切换系统，批量接收提供短信验证、语音验证的平台。 -/
  category3BulkAccountsSwitchingAndVerificationPlatforms : FactStatus
  /-- （四）其他用于实施电信网络诈骗等违法犯罪的设备、软件。 -/
  category4OtherFraudDevicesOrSoftware : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14DeviceCategories :
    LegalModel (DeviceCategoriesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 14 "1"
       "任何单位和个人不得非法制造、买卖、提供或者使用下列设备、软件："
     methods := [.literal]
     conclusion := "第14条第一款（一）至（四）任一成立的，属于前款所列设备、软件；四类均不成立的不属于。"
     scopeNote := "只核第14条第一款（一）至（四）四类设备、软件的择一：各类设备、软件的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于第14条第一款（一）至（四）中任一类设备、软件。"] },
   fun f =>
     ((f.category1BulkCardInsertionDevice.or
        f.category2CallerIdChangeVirtualDialOrIllegalAccess).or
       f.category3BulkAccountsSwitchingAndVerificationPlatforms).or
      f.category4OtherFraudDevicesOrSoftware⟩

theorem art14_device_categories_iff (f : DeviceCategoriesFacts) :
    art14DeviceCategories.expected f = .established ↔
      (f.category1BulkCardInsertionDevice = .established ∨
        f.category2CallerIdChangeVirtualDialOrIllegalAccess = .established ∨
        f.category3BulkAccountsSwitchingAndVerificationPlatforms = .established ∨
        f.category4OtherFraudDevicesOrSoftware = .established) := by
  unfold art14DeviceCategories
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art14_device_categories_negated_iff (f : DeviceCategoriesFacts) :
    art14DeviceCategories.expected f = .negated ↔
      (f.category1BulkCardInsertionDevice = .negated ∧
        f.category2CallerIdChangeVirtualDialOrIllegalAccess = .negated ∧
        f.category3BulkAccountsSwitchingAndVerificationPlatforms = .negated ∧
        f.category4OtherFraudDevicesOrSoftware = .negated) := by
  unfold art14DeviceCategories
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art14_device_categories_edges :
    art14DeviceCategories.expected ⟨.established, .negated, .negated, .negated⟩ = .established ∧
    art14DeviceCategories.expected ⟨.negated, .established, .negated, .negated⟩ = .established ∧
    art14DeviceCategories.expected ⟨.negated, .negated, .established, .negated⟩ = .established ∧
    art14DeviceCategories.expected ⟨.negated, .negated, .negated, .established⟩ = .established ∧
    art14DeviceCategories.expected ⟨.negated, .negated, .negated, .negated⟩ = .negated ∧
    art14DeviceCategories.expected ⟨.undetermined, .negated, .negated, .negated⟩ = .undetermined := by
  decide

/-! ## 三、第14条第二款：技术措施识别阻断与报告 -/

@[legal_model] structure ProviderBlockingAndReportingFacts where
  /-- 电信业务经营者、互联网服务提供者。 -/
  isTelecomOperatorOrInternetServiceProvider : FactStatus
  /-- 采取技术措施，及时识别、阻断前款规定的非法设备、软件接入网络。 -/
  takesTechnicalMeasuresToIdentifyAndBlock : FactStatus
  /-- 向公安机关和相关行业主管部门报告。 -/
  reportsToPublicSecurityAndIndustryAuthority : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14ProviderBlockingAndReporting :
    LegalModel (ProviderBlockingAndReportingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 14 "2"
       "电信业务经营者、互联网服务提供者应当采取技术措施，及时识别、阻断前款规定的非法设备、软件接入网络，并向公安机关和相关行业主管部门报告。"
     methods := [.literal]
     conclusion := "电信业务经营者、互联网服务提供者 ∧ 采取技术措施及时识别、阻断非法设备、软件接入网络 ∧ 向公安机关和相关行业主管部门报告的，第14条第二款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第14条第二款识别阻断报告的三要件：“技术措施”“及时识别、阻断”“公安机关和相关行业主管部门”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否电信业务经营者、互联网服务提供者，是否采取技术措施及时识别、阻断前款规定非法设备、软件接入网络，是否向公安机关和相关行业主管部门报告。"] },
   fun f =>
     (f.isTelecomOperatorOrInternetServiceProvider.and
        f.takesTechnicalMeasuresToIdentifyAndBlock).and
       f.reportsToPublicSecurityAndIndustryAuthority⟩

theorem art14_provider_blocking_and_reporting_iff (f : ProviderBlockingAndReportingFacts) :
    art14ProviderBlockingAndReporting.expected f = .established ↔
      (f.isTelecomOperatorOrInternetServiceProvider = .established ∧
        f.takesTechnicalMeasuresToIdentifyAndBlock = .established ∧
        f.reportsToPublicSecurityAndIndustryAuthority = .established) := by
  unfold art14ProviderBlockingAndReporting
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art14_provider_blocking_and_reporting_negated_iff
    (f : ProviderBlockingAndReportingFacts) :
    art14ProviderBlockingAndReporting.expected f = .negated ↔
      (f.isTelecomOperatorOrInternetServiceProvider = .negated ∨
        f.takesTechnicalMeasuresToIdentifyAndBlock = .negated ∨
        f.reportsToPublicSecurityAndIndustryAuthority = .negated) := by
  unfold art14ProviderBlockingAndReporting
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art14_provider_blocking_and_reporting_edges :
    art14ProviderBlockingAndReporting.expected ⟨.established, .established, .established⟩ = .established ∧
    art14ProviderBlockingAndReporting.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art14ProviderBlockingAndReporting.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art14ProviderBlockingAndReporting.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art14ProviderBlockingAndReporting.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art14ProhibitedConduct.reading.source.provision.article.base,
        art14ProhibitedConduct.reading.source.provision.paragraph),
      (art14DeviceCategories.reading.source.provision.article.base,
        art14DeviceCategories.reading.source.provision.paragraph),
      (art14ProviderBlockingAndReporting.reading.source.provision.article.base,
        art14ProviderBlockingAndReporting.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(14, "1"), (14, "1"), (14, "2")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.IllegalDevices
