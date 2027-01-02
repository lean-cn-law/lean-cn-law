import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第三十三条：国家网络身份认证公共服务建设与涉诈异常账号重新核验

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第三十三条：

国家推进网络身份认证公共服务建设，支持个人、企业自愿使用，电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者对存在涉诈异常的电话卡、银行账户、支付账户、互联网账号，可以通过国家网络身份认证公共服务对用户身份重新进行核验。

本模块核验第33条的两组要件：
公共服务建设：国家推进网络身份认证公共服务建设 ∧ 支持个人、企业自愿使用 → 第33条第一款要求成立；
重新核验：属于电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者 ∧ 存在涉诈异常的电话卡、银行账户、支付账户、互联网账号 ∧ 通过国家网络身份认证公共服务对用户身份重新核验 → 第33条第二款要求成立。
“国家网络身份认证公共服务”“自愿使用”“涉诈异常的电话卡、银行账户、支付账户、互联网账号”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.IdentityAuthentication

open CnLaw CnLaw.Organization

/-! ## 一、第33条第一句：网络身份认证公共服务建设 -/

@[legal_model] structure PublicServiceConstructionFacts where
  /-- 国家推进网络身份认证公共服务建设。 -/
  statePromotesPublicServiceConstruction : FactStatus
  /-- 支持个人、企业自愿使用。 -/
  supportsVoluntaryUseByIndividualsAndEnterprises : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art33PublicServiceConstruction :
    LegalModel (PublicServiceConstructionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 33 "1"
       "国家推进网络身份认证公共服务建设，支持个人、企业自愿使用"
     methods := [.literal]
     conclusion := "国家推进网络身份认证公共服务建设 ∧ 支持个人、企业自愿使用的，第33条第一句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第33条第一句的二要件：“网络身份认证公共服务”“自愿使用”的认定由外部事实或有权解释核定。"
     externalFacts := ["国家是否推进网络身份认证公共服务建设，是否支持个人、企业自愿使用。"] },
   fun f =>
     f.statePromotesPublicServiceConstruction.and
       f.supportsVoluntaryUseByIndividualsAndEnterprises⟩

theorem art33_public_service_construction_iff (f : PublicServiceConstructionFacts) :
    art33PublicServiceConstruction.expected f = .established ↔
      (f.statePromotesPublicServiceConstruction = .established ∧
        f.supportsVoluntaryUseByIndividualsAndEnterprises = .established) := by
  unfold art33PublicServiceConstruction
  simp only [FactStatus.and_eq_established_iff]

theorem art33_public_service_construction_negated_iff (f : PublicServiceConstructionFacts) :
    art33PublicServiceConstruction.expected f = .negated ↔
      (f.statePromotesPublicServiceConstruction = .negated ∨
        f.supportsVoluntaryUseByIndividualsAndEnterprises = .negated) := by
  unfold art33PublicServiceConstruction
  simp only [FactStatus.and_eq_negated_iff]

theorem art33_public_service_construction_edges :
    art33PublicServiceConstruction.expected ⟨.established, .established⟩ = .established ∧
    art33PublicServiceConstruction.expected ⟨.negated, .established⟩ = .negated ∧
    art33PublicServiceConstruction.expected ⟨.established, .negated⟩ = .negated ∧
    art33PublicServiceConstruction.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第33条第二句：通过国家服务对涉诈异常卡账户账号重新核验 -/

@[legal_model] structure ReVerificationViaPublicServiceFacts where
  /-- 电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者。 -/
  isListedOperatorOrInstitution : FactStatus
  /-- 存在涉诈异常的电话卡、银行账户、支付账户、互联网账号。 -/
  hasAbnormalCardsAccountsOrInternetAccounts : FactStatus
  /-- 通过国家网络身份认证公共服务对用户身份重新进行核验。 -/
  reVerifiesIdentityThroughNationalPublicService : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art33ReVerificationViaPublicService :
    LegalModel (ReVerificationViaPublicServiceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 33 "1"
       "电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者对存在涉诈异常的电话卡、银行账户、支付账户、互联网账号，可以通过国家网络身份认证公共服务对用户身份重新进行核验。"
     methods := [.literal]
     conclusion := "属于所列经营者或机构 ∧ 存在涉诈异常卡账户账号 ∧ 通过国家网络身份认证公共服务对用户身份重新核验的，第33条第二句权限成立；三要件之一不成立的不成立。"
     scopeNote := "只核第33条第二句重新核验的三要件：“涉诈异常的电话卡、银行账户、支付账户、互联网账号”“国家网络身份认证公共服务”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者，是否存在涉诈异常的电话卡、银行账户、支付账户、互联网账号，是否通过国家网络身份认证公共服务对用户身份重新进行核验。"] },
   fun f =>
     (f.isListedOperatorOrInstitution.and f.hasAbnormalCardsAccountsOrInternetAccounts).and
       f.reVerifiesIdentityThroughNationalPublicService⟩

theorem art33_reverification_via_public_service_iff (f : ReVerificationViaPublicServiceFacts) :
    art33ReVerificationViaPublicService.expected f = .established ↔
      (f.isListedOperatorOrInstitution = .established ∧
        f.hasAbnormalCardsAccountsOrInternetAccounts = .established ∧
        f.reVerifiesIdentityThroughNationalPublicService = .established) := by
  unfold art33ReVerificationViaPublicService
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art33_reverification_via_public_service_negated_iff
    (f : ReVerificationViaPublicServiceFacts) :
    art33ReVerificationViaPublicService.expected f = .negated ↔
      (f.isListedOperatorOrInstitution = .negated ∨
        f.hasAbnormalCardsAccountsOrInternetAccounts = .negated ∨
        f.reVerifiesIdentityThroughNationalPublicService = .negated) := by
  unfold art33ReVerificationViaPublicService
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art33_reverification_via_public_service_edges :
    art33ReVerificationViaPublicService.expected ⟨.established, .established, .established⟩ = .established ∧
    art33ReVerificationViaPublicService.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art33ReVerificationViaPublicService.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art33ReVerificationViaPublicService.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art33ReVerificationViaPublicService.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art33PublicServiceConstruction.reading.source.provision.article.base,
        art33PublicServiceConstruction.reading.source.provision.paragraph),
      (art33ReVerificationViaPublicService.reading.source.provision.article.base,
        art33ReVerificationViaPublicService.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(33, "1"), (33, "1")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.IdentityAuthentication
