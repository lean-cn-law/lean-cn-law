import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第二十二条：涉诈异常互联网账号重新核验与关联账号处置

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第二十二条：

互联网服务提供者对监测识别的涉诈异常账号应当重新核验，根据国家有关规定采取限制功能、暂停服务等处置措施。

互联网服务提供者应当根据公安机关、电信主管部门要求，对涉案电话卡、涉诈异常电话卡所关联注册的有关互联网账号进行核验，根据风险情况，采取限期改正、限制功能、暂停使用、关闭账号、禁止重新注册等处置措施。

本模块核验第22条的两组要件：
异常账号重新核验：互联网服务提供者 ∧ 监测识别的涉诈异常账号 ∧ 重新核验 ∧ 根据国家有关规定采取限制功能、暂停服务等处置措施 → 第22条第一款要求成立；
关联账号核验处置：互联网服务提供者 ∧ 根据公安机关、电信主管部门要求 ∧ 对涉案电话卡、涉诈异常电话卡所关联注册的有关互联网账号进行核验 ∧ 根据风险情况采取处置措施 → 第22条第二款要求成立。
“涉诈异常账号”“国家有关规定”“公安机关、电信主管部门要求”“涉案电话卡、涉诈异常电话卡所关联注册的有关互联网账号”“风险情况”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.InternetAccounts

open CnLaw CnLaw.Organization

/-! ## 一、第22条第一款：涉诈异常账号重新核验 -/

@[legal_model] structure AbnormalAccountReverificationFacts where
  /-- 互联网服务提供者。 -/
  isInternetServiceProvider : FactStatus
  /-- 监测识别的涉诈异常账号。 -/
  identifiesSuspectedFraudAbnormalAccounts : FactStatus
  /-- 重新核验。 -/
  reVerifies : FactStatus
  /-- 根据国家有关规定采取限制功能、暂停服务等处置措施。 -/
  takesDisposalMeasuresAccordingToStateRegulations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22AbnormalAccountReverification :
    LegalModel (AbnormalAccountReverificationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 22 "1"
       "互联网服务提供者对监测识别的涉诈异常账号应当重新核验，根据国家有关规定采取限制功能、暂停服务等处置措施。"
     methods := [.literal]
     conclusion := "互联网服务提供者 ∧ 监测识别的涉诈异常账号 ∧ 重新核验 ∧ 根据国家有关规定采取限制功能、暂停服务等处置措施的，第22条第一款要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第22条第一款异常账号重新核验的四要件：“涉诈异常账号”“国家有关规定”“限制功能、暂停服务等处置措施”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否互联网服务提供者，是否监测识别的涉诈异常账号，是否重新核验，是否根据国家有关规定采取限制功能、暂停服务等处置措施。"] },
   fun f =>
     ((f.isInternetServiceProvider.and f.identifiesSuspectedFraudAbnormalAccounts).and
        f.reVerifies).and f.takesDisposalMeasuresAccordingToStateRegulations⟩

theorem art22_abnormal_account_reverification_iff (f : AbnormalAccountReverificationFacts) :
    art22AbnormalAccountReverification.expected f = .established ↔
      (f.isInternetServiceProvider = .established ∧
        f.identifiesSuspectedFraudAbnormalAccounts = .established ∧
        f.reVerifies = .established ∧
        f.takesDisposalMeasuresAccordingToStateRegulations = .established) := by
  unfold art22AbnormalAccountReverification
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art22_abnormal_account_reverification_negated_iff
    (f : AbnormalAccountReverificationFacts) :
    art22AbnormalAccountReverification.expected f = .negated ↔
      (f.isInternetServiceProvider = .negated ∨
        f.identifiesSuspectedFraudAbnormalAccounts = .negated ∨
        f.reVerifies = .negated ∨
        f.takesDisposalMeasuresAccordingToStateRegulations = .negated) := by
  unfold art22AbnormalAccountReverification
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art22_abnormal_account_reverification_edges :
    art22AbnormalAccountReverification.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art22AbnormalAccountReverification.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art22AbnormalAccountReverification.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art22AbnormalAccountReverification.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art22AbnormalAccountReverification.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art22AbnormalAccountReverification.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第22条第二款：涉案及异常电话卡关联账号核验处置 -/

@[legal_model] structure AssociatedAccountVerificationFacts where
  /-- 互联网服务提供者。 -/
  isInternetServiceProvider : FactStatus
  /-- 根据公安机关、电信主管部门要求。 -/
  onPublicSecurityOrTelecomAuthorityRequest : FactStatus
  /-- 对涉案电话卡、涉诈异常电话卡所关联注册的有关互联网账号进行核验。 -/
  verifiesAssociatedInternetAccounts : FactStatus
  /-- 根据风险情况采取限期改正、限制功能、暂停使用、关闭账号、禁止重新注册等处置措施。 -/
  takesRiskBasedMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22AssociatedAccountVerification :
    LegalModel (AssociatedAccountVerificationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 22 "2"
       "互联网服务提供者应当根据公安机关、电信主管部门要求，对涉案电话卡、涉诈异常电话卡所关联注册的有关互联网账号进行核验，根据风险情况，采取限期改正、限制功能、暂停使用、关闭账号、禁止重新注册等处置措施。"
     methods := [.literal]
     conclusion := "互联网服务提供者 ∧ 根据公安机关、电信主管部门要求 ∧ 对涉案电话卡、涉诈异常电话卡所关联注册的有关互联网账号进行核验 ∧ 根据风险情况采取处置措施的，第22条第二款要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第22条第二款关联账号核验处置的四要件：“公安机关、电信主管部门要求”“涉案电话卡、涉诈异常电话卡所关联注册的有关互联网账号”“风险情况”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否互联网服务提供者，是否根据公安机关、电信主管部门要求，是否对涉案电话卡、涉诈异常电话卡所关联注册的有关互联网账号进行核验，是否根据风险情况采取处置措施。"] },
   fun f =>
     ((f.isInternetServiceProvider.and f.onPublicSecurityOrTelecomAuthorityRequest).and
        f.verifiesAssociatedInternetAccounts).and f.takesRiskBasedMeasures⟩

theorem art22_associated_account_verification_iff (f : AssociatedAccountVerificationFacts) :
    art22AssociatedAccountVerification.expected f = .established ↔
      (f.isInternetServiceProvider = .established ∧
        f.onPublicSecurityOrTelecomAuthorityRequest = .established ∧
        f.verifiesAssociatedInternetAccounts = .established ∧
        f.takesRiskBasedMeasures = .established) := by
  unfold art22AssociatedAccountVerification
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art22_associated_account_verification_negated_iff
    (f : AssociatedAccountVerificationFacts) :
    art22AssociatedAccountVerification.expected f = .negated ↔
      (f.isInternetServiceProvider = .negated ∨
        f.onPublicSecurityOrTelecomAuthorityRequest = .negated ∨
        f.verifiesAssociatedInternetAccounts = .negated ∨
        f.takesRiskBasedMeasures = .negated) := by
  unfold art22AssociatedAccountVerification
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art22_associated_account_verification_edges :
    art22AssociatedAccountVerification.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art22AssociatedAccountVerification.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art22AssociatedAccountVerification.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art22AssociatedAccountVerification.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art22AssociatedAccountVerification.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art22AssociatedAccountVerification.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art22AbnormalAccountReverification.reading.source.provision.article.base,
        art22AbnormalAccountReverification.reading.source.provision.paragraph),
      (art22AssociatedAccountVerification.reading.source.provision.article.base,
        art22AssociatedAccountVerification.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(22, "1"), (22, "2")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.InternetAccounts
