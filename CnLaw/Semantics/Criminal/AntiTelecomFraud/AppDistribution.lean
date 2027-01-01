import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第二十三条：移动互联网应用程序许可备案、封装分发核验与涉诈应用监测

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第二十三条：

设立移动互联网应用程序应当按照国家有关规定向电信主管部门办理许可或者备案手续。

为应用程序提供封装、分发服务的，应当登记并核验应用程序开发运营者的真实身份信息，核验应用程序的功能、用途。

公安、电信、网信等部门和电信业务经营者、互联网服务提供者应当加强对分发平台以外途径下载传播的涉诈应用程序重点监测、及时处置。

本模块核验第23条的三组要件：
许可备案：设立移动互联网应用程序 ∧ 按照国家有关规定向电信主管部门办理许可或者备案手续 → 第23条第一款要求成立；
封装分发核验：为应用程序提供封装、分发服务 ∧ 登记并核验应用程序开发运营者真实身份信息 ∧ 核验应用程序的功能、用途 → 第23条第二款要求成立；
涉诈应用监测：公安、电信、网信等部门和电信业务经营者、互联网服务提供者 ∧ 加强对分发平台以外途径下载传播的涉诈应用程序重点监测、及时处置 → 第23条第三款要求成立。
“国家有关规定”“封装、分发服务”“应用程序开发运营者的真实身份信息”“应用程序的功能、用途”“分发平台以外途径”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.AppDistribution

open CnLaw CnLaw.Organization

/-! ## 一、第23条第一款：移动互联网应用程序许可备案 -/

@[legal_model] structure AppFilingFacts where
  /-- 设立移动互联网应用程序。 -/
  establishesMobileApplication : FactStatus
  /-- 按照国家有关规定向电信主管部门办理许可或者备案手续。 -/
  handlesLicenseOrFilingWithTelecomAuthority : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art23AppFiling :
    LegalModel (AppFilingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 23 "1"
       "设立移动互联网应用程序应当按照国家有关规定向电信主管部门办理许可或者备案手续。"
     methods := [.literal]
     conclusion := "设立移动互联网应用程序 ∧ 按照国家有关规定向电信主管部门办理许可或者备案手续的，第23条第一款要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第23条第一款许可备案的二要件：“国家有关规定”“电信主管部门许可或者备案”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否设立移动互联网应用程序，是否按照国家有关规定向电信主管部门办理许可或者备案手续。"] },
   fun f => f.establishesMobileApplication.and f.handlesLicenseOrFilingWithTelecomAuthority⟩

theorem art23_app_filing_iff (f : AppFilingFacts) :
    art23AppFiling.expected f = .established ↔
      (f.establishesMobileApplication = .established ∧
        f.handlesLicenseOrFilingWithTelecomAuthority = .established) := by
  unfold art23AppFiling
  simp only [FactStatus.and_eq_established_iff]

theorem art23_app_filing_negated_iff (f : AppFilingFacts) :
    art23AppFiling.expected f = .negated ↔
      (f.establishesMobileApplication = .negated ∨
        f.handlesLicenseOrFilingWithTelecomAuthority = .negated) := by
  unfold art23AppFiling
  simp only [FactStatus.and_eq_negated_iff]

theorem art23_app_filing_edges :
    art23AppFiling.expected ⟨.established, .established⟩ = .established ∧
    art23AppFiling.expected ⟨.negated, .established⟩ = .negated ∧
    art23AppFiling.expected ⟨.established, .negated⟩ = .negated ∧
    art23AppFiling.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第23条第二款：封装分发服务核验 -/

@[legal_model] structure AppPackagingDistributionFacts where
  /-- 为应用程序提供封装、分发服务。 -/
  providesPackagingOrDistributionServices : FactStatus
  /-- 登记并核验应用程序开发运营者的真实身份信息。 -/
  registersAndVerifiesDeveloperRealIdentity : FactStatus
  /-- 核验应用程序的功能、用途。 -/
  verifiesApplicationFunctionsAndUses : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art23AppPackagingDistribution :
    LegalModel (AppPackagingDistributionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 23 "2"
       "为应用程序提供封装、分发服务的，应当登记并核验应用程序开发运营者的真实身份信息，核验应用程序的功能、用途。"
     methods := [.literal]
     conclusion := "提供封装、分发服务 ∧ 登记并核验开发运营者真实身份信息 ∧ 核验应用程序功能、用途的，第23条第二款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第23条第二款封装分发核验的三要件：“封装、分发服务”“应用程序开发运营者的真实身份信息”“应用程序的功能、用途”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为应用程序提供封装、分发服务，是否登记并核验应用程序开发运营者的真实身份信息，是否核验应用程序的功能、用途。"] },
   fun f =>
     (f.providesPackagingOrDistributionServices.and
        f.registersAndVerifiesDeveloperRealIdentity).and
       f.verifiesApplicationFunctionsAndUses⟩

theorem art23_app_packaging_distribution_iff (f : AppPackagingDistributionFacts) :
    art23AppPackagingDistribution.expected f = .established ↔
      (f.providesPackagingOrDistributionServices = .established ∧
        f.registersAndVerifiesDeveloperRealIdentity = .established ∧
        f.verifiesApplicationFunctionsAndUses = .established) := by
  unfold art23AppPackagingDistribution
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art23_app_packaging_distribution_negated_iff (f : AppPackagingDistributionFacts) :
    art23AppPackagingDistribution.expected f = .negated ↔
      (f.providesPackagingOrDistributionServices = .negated ∨
        f.registersAndVerifiesDeveloperRealIdentity = .negated ∨
        f.verifiesApplicationFunctionsAndUses = .negated) := by
  unfold art23AppPackagingDistribution
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art23_app_packaging_distribution_edges :
    art23AppPackagingDistribution.expected ⟨.established, .established, .established⟩ = .established ∧
    art23AppPackagingDistribution.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art23AppPackagingDistribution.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art23AppPackagingDistribution.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art23AppPackagingDistribution.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 三、第23条第三款：分发平台以外途径涉诈应用监测处置 -/

@[legal_model] structure NonPlatformAppMonitoringFacts where
  /-- 公安、电信、网信等部门和电信业务经营者、互联网服务提供者。 -/
  isRelevantDepartmentOrOperator : FactStatus
  /-- 加强对分发平台以外途径下载传播的涉诈应用程序重点监测、及时处置。 -/
  strengthensMonitoringAndTimelyDisposal : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art23NonPlatformMonitoring :
    LegalModel (NonPlatformAppMonitoringFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 23 "3"
       "公安、电信、网信等部门和电信业务经营者、互联网服务提供者应当加强对分发平台以外途径下载传播的涉诈应用程序重点监测、及时处置。"
     methods := [.literal]
     conclusion := "属于公安、电信、网信等部门或电信业务经营者、互联网服务提供者 ∧ 加强对分发平台以外途径下载传播的涉诈应用程序重点监测、及时处置的，第23条第三款要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第23条第三款监测处置的二要件：“分发平台以外途径下载传播的涉诈应用程序”“重点监测、及时处置”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否公安、电信、网信等部门和电信业务经营者、互联网服务提供者，是否加强对分发平台以外途径下载传播的涉诈应用程序重点监测、及时处置。"] },
   fun f =>
     f.isRelevantDepartmentOrOperator.and
       f.strengthensMonitoringAndTimelyDisposal⟩

theorem art23_non_platform_monitoring_iff (f : NonPlatformAppMonitoringFacts) :
    art23NonPlatformMonitoring.expected f = .established ↔
      (f.isRelevantDepartmentOrOperator = .established ∧
        f.strengthensMonitoringAndTimelyDisposal = .established) := by
  unfold art23NonPlatformMonitoring
  simp only [FactStatus.and_eq_established_iff]

theorem art23_non_platform_monitoring_negated_iff (f : NonPlatformAppMonitoringFacts) :
    art23NonPlatformMonitoring.expected f = .negated ↔
      (f.isRelevantDepartmentOrOperator = .negated ∨
        f.strengthensMonitoringAndTimelyDisposal = .negated) := by
  unfold art23NonPlatformMonitoring
  simp only [FactStatus.and_eq_negated_iff]

theorem art23_non_platform_monitoring_edges :
    art23NonPlatformMonitoring.expected ⟨.established, .established⟩ = .established ∧
    art23NonPlatformMonitoring.expected ⟨.negated, .established⟩ = .negated ∧
    art23NonPlatformMonitoring.expected ⟨.established, .negated⟩ = .negated ∧
    art23NonPlatformMonitoring.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art23AppFiling.reading.source.provision.article.base,
        art23AppFiling.reading.source.provision.paragraph),
      (art23AppPackagingDistribution.reading.source.provision.article.base,
        art23AppPackagingDistribution.reading.source.provision.paragraph),
      (art23NonPlatformMonitoring.reading.source.provision.article.base,
        art23NonPlatformMonitoring.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(23, "1"), (23, "2"), (23, "3")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.AppDistribution
