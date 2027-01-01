import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第二十一条：互联网服务真实身份信息要求与不得提供服务

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第二十一条：

电信业务经营者、互联网服务提供者为用户提供下列服务，在与用户签订协议或者确认提供服务时，应当依法要求用户提供真实身份信息，用户不提供真实身份信息的，不得提供服务：

（一）提供互联网接入服务；

（二）提供网络代理等网络地址转换服务；

（三）提供互联网域名注册、服务器托管、空间租用、云服务、内容分发服务；

（四）提供信息、软件发布服务，或者提供即时通讯、网络交易、网络游戏、网络直播发布、广告推广服务。

本模块核验第21条的三组要件：
要求提供真实身份信息：电信业务经营者、互联网服务提供者 ∧ 提供下列服务 ∧ 签订协议或者确认提供服务时依法要求用户提供真实身份信息 → 第21条第一款要求成立；
不提供真实身份信息时不得提供服务：用户不提供真实身份信息 ∧ 不得提供服务 → 第21条禁止要求成立；
所列服务范围：（一）至（四）任一成立 → 属于第21条所列服务。
“互联网接入服务”“网络代理等网络地址转换服务”“互联网域名注册、服务器托管、空间租用、云服务、内容分发服务”“信息、软件发布服务，即时通讯、网络交易、网络游戏、网络直播发布、广告推广服务”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.InternetIdentity

open CnLaw CnLaw.Organization

/-! ## 一、第21条第一款：签订协议或确认服务时要求真实身份信息 -/

@[legal_model] structure RealIdentityRequirementFacts where
  /-- 电信业务经营者、互联网服务提供者。 -/
  isTelecomOperatorOrInternetServiceProvider : FactStatus
  /-- 为用户提供下列服务。 -/
  providesListedServices : FactStatus
  /-- 在与用户签订协议或者确认提供服务时，应当依法要求用户提供真实身份信息。 -/
  requiresUserRealIdentityInfoWhenSigningOrConfirming : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21RealIdentityRequirement :
    LegalModel (RealIdentityRequirementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 21 "1"
       "电信业务经营者、互联网服务提供者为用户提供下列服务，在与用户签订协议或者确认提供服务时，应当依法要求用户提供真实身份信息，用户不提供真实身份信息的，不得提供服务："
     methods := [.literal]
     conclusion := "电信业务经营者或互联网服务提供者 ∧ 提供下列服务 ∧ 在签订协议或确认服务时依法要求用户提供真实身份信息的，第21条第一款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第21条第一款真实身份信息要求的三要件：“下列服务”“签订协议或者确认提供服务”“真实身份信息”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否电信业务经营者、互联网服务提供者，是否提供下列服务，是否在签订协议或者确认提供服务时依法要求用户提供真实身份信息。"] },
   fun f =>
     (f.isTelecomOperatorOrInternetServiceProvider.and f.providesListedServices).and
       f.requiresUserRealIdentityInfoWhenSigningOrConfirming⟩

theorem art21_real_identity_requirement_iff (f : RealIdentityRequirementFacts) :
    art21RealIdentityRequirement.expected f = .established ↔
      (f.isTelecomOperatorOrInternetServiceProvider = .established ∧
        f.providesListedServices = .established ∧
        f.requiresUserRealIdentityInfoWhenSigningOrConfirming = .established) := by
  unfold art21RealIdentityRequirement
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art21_real_identity_requirement_negated_iff (f : RealIdentityRequirementFacts) :
    art21RealIdentityRequirement.expected f = .negated ↔
      (f.isTelecomOperatorOrInternetServiceProvider = .negated ∨
        f.providesListedServices = .negated ∨
        f.requiresUserRealIdentityInfoWhenSigningOrConfirming = .negated) := by
  unfold art21RealIdentityRequirement
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art21_real_identity_requirement_edges :
    art21RealIdentityRequirement.expected ⟨.established, .established, .established⟩ = .established ∧
    art21RealIdentityRequirement.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art21RealIdentityRequirement.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art21RealIdentityRequirement.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art21RealIdentityRequirement.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第21条第一款第二句：用户不提供真实身份信息的不得提供服务 -/

@[legal_model] structure NoServiceWithoutIdentityFacts where
  /-- 用户不提供真实身份信息。 -/
  userDoesNotProvideRealIdentityInfo : FactStatus
  /-- 不得提供服务。 -/
  doesNotProvideService : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21NoServiceWithoutIdentity :
    LegalModel (NoServiceWithoutIdentityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 21 "1"
       "用户不提供真实身份信息的，不得提供服务"
     methods := [.literal]
     conclusion := "用户不提供真实身份信息 ∧ 不得提供服务的，第21条禁止要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第21条“用户不提供真实身份信息的，不得提供服务”的二要件：“真实身份信息”的认定由外部事实或有权解释核定。"
     externalFacts := ["用户是否不提供真实身份信息，是否不得提供服务。"] },
   fun f =>
     f.userDoesNotProvideRealIdentityInfo.and f.doesNotProvideService⟩

theorem art21_no_service_without_identity_iff (f : NoServiceWithoutIdentityFacts) :
    art21NoServiceWithoutIdentity.expected f = .established ↔
      (f.userDoesNotProvideRealIdentityInfo = .established ∧
        f.doesNotProvideService = .established) := by
  unfold art21NoServiceWithoutIdentity
  simp only [FactStatus.and_eq_established_iff]

theorem art21_no_service_without_identity_negated_iff (f : NoServiceWithoutIdentityFacts) :
    art21NoServiceWithoutIdentity.expected f = .negated ↔
      (f.userDoesNotProvideRealIdentityInfo = .negated ∨
        f.doesNotProvideService = .negated) := by
  unfold art21NoServiceWithoutIdentity
  simp only [FactStatus.and_eq_negated_iff]

theorem art21_no_service_without_identity_edges :
    art21NoServiceWithoutIdentity.expected ⟨.established, .established⟩ = .established ∧
    art21NoServiceWithoutIdentity.expected ⟨.negated, .established⟩ = .negated ∧
    art21NoServiceWithoutIdentity.expected ⟨.established, .negated⟩ = .negated ∧
    art21NoServiceWithoutIdentity.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 三、第21条：（一）至（四）所列服务范围 -/

@[legal_model] structure InternetServiceCategoriesFacts where
  /-- （一）互联网接入服务。 -/
  category1InternetAccessService : FactStatus
  /-- （二）网络代理等网络地址转换服务。 -/
  category2NetworkProxyOrAddressTranslationService : FactStatus
  /-- （三）互联网域名注册、服务器托管、空间租用、云服务、内容分发服务。 -/
  category3DomainHostingCloudOrCDNService : FactStatus
  /-- （四）信息、软件发布服务，或者即时通讯、网络交易、网络游戏、网络直播发布、广告推广服务。 -/
  category4InformationSoftwarePublishingOrCommunicationTradeGameLiveAdServices : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21ServiceCategories :
    LegalModel (InternetServiceCategoriesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 21 "1"
       "电信业务经营者、互联网服务提供者为用户提供下列服务，在与用户签订协议或者确认提供服务时，应当依法要求用户提供真实身份信息，用户不提供真实身份信息的，不得提供服务："
     methods := [.literal]
     conclusion := "第21条（一）至（四）任一成立的，属于下列服务；四类均不成立的不属于。"
     scopeNote := "只核第21条（一）至（四）四类服务的择一：各类服务的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于第21条（一）至（四）中任一类服务。"] },
   fun f =>
     ((f.category1InternetAccessService.or
        f.category2NetworkProxyOrAddressTranslationService).or
       f.category3DomainHostingCloudOrCDNService).or
      f.category4InformationSoftwarePublishingOrCommunicationTradeGameLiveAdServices⟩

theorem art21_service_categories_iff (f : InternetServiceCategoriesFacts) :
    art21ServiceCategories.expected f = .established ↔
      (f.category1InternetAccessService = .established ∨
        f.category2NetworkProxyOrAddressTranslationService = .established ∨
        f.category3DomainHostingCloudOrCDNService = .established ∨
        f.category4InformationSoftwarePublishingOrCommunicationTradeGameLiveAdServices = .established) := by
  unfold art21ServiceCategories
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art21_service_categories_negated_iff (f : InternetServiceCategoriesFacts) :
    art21ServiceCategories.expected f = .negated ↔
      (f.category1InternetAccessService = .negated ∧
        f.category2NetworkProxyOrAddressTranslationService = .negated ∧
        f.category3DomainHostingCloudOrCDNService = .negated ∧
        f.category4InformationSoftwarePublishingOrCommunicationTradeGameLiveAdServices = .negated) := by
  unfold art21ServiceCategories
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art21_service_categories_edges :
    art21ServiceCategories.expected ⟨.established, .negated, .negated, .negated⟩ = .established ∧
    art21ServiceCategories.expected ⟨.negated, .established, .negated, .negated⟩ = .established ∧
    art21ServiceCategories.expected ⟨.negated, .negated, .established, .negated⟩ = .established ∧
    art21ServiceCategories.expected ⟨.negated, .negated, .negated, .established⟩ = .established ∧
    art21ServiceCategories.expected ⟨.negated, .negated, .negated, .negated⟩ = .negated ∧
    art21ServiceCategories.expected ⟨.undetermined, .negated, .negated, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art21RealIdentityRequirement.reading.source.provision.article.base,
        art21RealIdentityRequirement.reading.source.provision.paragraph),
      (art21NoServiceWithoutIdentity.reading.source.provision.article.base,
        art21NoServiceWithoutIdentity.reading.source.provision.paragraph),
      (art21ServiceCategories.reading.source.provision.article.base,
        art21ServiceCategories.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(21, "1"), (21, "1"), (21, "1")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.InternetIdentity
