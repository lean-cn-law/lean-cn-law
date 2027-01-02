import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第十一条：涉诈异常电话卡用户重新实名核验与功能限制

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第十一条：

电信业务经营者对监测识别的涉诈异常电话卡用户应当重新进行实名核验，根据风险等级采取有区别的、相应的核验措施。对未按规定核验或者核验未通过的，电信业务经营者可以限制、暂停有关电话卡功能。

本模块核验第11条的两组要件：
重新核验：电信业务经营者 ∧ 监测识别的涉诈异常电话卡用户 ∧ 重新进行实名核验 ∧ 根据风险等级采取有区别的、相应的核验措施 → 第11条第一句要求成立；
功能限制：未按规定核验或者核验未通过 ∧ 限制、暂停有关电话卡功能 → 第11条第二句权限成立。
“涉诈异常电话卡用户”“风险等级”“有区别的、相应的核验措施”“核验未通过”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.Reverification

open CnLaw CnLaw.Organization

/-! ## 一、第11条第一句：重新实名核验与分级核验措施 -/

@[legal_model] structure ReverificationFacts where
  /-- 电信业务经营者。 -/
  isTelecomBusinessOperator : FactStatus
  /-- 监测识别的涉诈异常电话卡用户。 -/
  identifiesSuspectedFraudAbnormalUsers : FactStatus
  /-- 重新进行实名核验。 -/
  reConductsRealNameVerification : FactStatus
  /-- 根据风险等级采取有区别的、相应的核验措施。 -/
  adoptsDifferentiatedMeasuresByRiskLevel : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11RealNameReverification :
    LegalModel (ReverificationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 11 "1"
       "电信业务经营者对监测识别的涉诈异常电话卡用户应当重新进行实名核验，根据风险等级采取有区别的、相应的核验措施。"
     methods := [.literal]
     conclusion := "电信业务经营者 ∧ 监测识别的涉诈异常电话卡用户 ∧ 重新进行实名核验 ∧ 根据风险等级采取有区别的、相应的核验措施的，第11条第一句要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第11条第一句重新核验的四要件：“涉诈异常电话卡用户”“风险等级”“有区别的、相应的核验措施”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否电信业务经营者，是否监测识别的涉诈异常电话卡用户，是否重新进行实名核验，是否根据风险等级采取有区别的、相应的核验措施。"] },
   fun f =>
     ((f.isTelecomBusinessOperator.and f.identifiesSuspectedFraudAbnormalUsers).and
        f.reConductsRealNameVerification).and f.adoptsDifferentiatedMeasuresByRiskLevel⟩

theorem art11_real_name_reverification_iff (f : ReverificationFacts) :
    art11RealNameReverification.expected f = .established ↔
      (f.isTelecomBusinessOperator = .established ∧
        f.identifiesSuspectedFraudAbnormalUsers = .established ∧
        f.reConductsRealNameVerification = .established ∧
        f.adoptsDifferentiatedMeasuresByRiskLevel = .established) := by
  unfold art11RealNameReverification
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art11_real_name_reverification_negated_iff (f : ReverificationFacts) :
    art11RealNameReverification.expected f = .negated ↔
      (f.isTelecomBusinessOperator = .negated ∨
        f.identifiesSuspectedFraudAbnormalUsers = .negated ∨
        f.reConductsRealNameVerification = .negated ∨
        f.adoptsDifferentiatedMeasuresByRiskLevel = .negated) := by
  unfold art11RealNameReverification
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art11_real_name_reverification_edges :
    art11RealNameReverification.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art11RealNameReverification.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art11RealNameReverification.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art11RealNameReverification.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art11RealNameReverification.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art11RealNameReverification.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第11条第二句：限制、暂停电话卡功能 -/

@[legal_model] structure FunctionRestrictionFacts where
  /-- 未按规定核验或者核验未通过。 -/
  failsVerificationOrNotVerifiedAccordingToRules : FactStatus
  /-- 限制、暂停有关电话卡功能。 -/
  restrictOrSuspendPhoneCardFunctions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11RestrictOrSuspend :
    LegalModel (FunctionRestrictionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 11 "1"
       "对未按规定核验或者核验未通过的，电信业务经营者可以限制、暂停有关电话卡功能。"
     methods := [.literal]
     conclusion := "未按规定核验或者核验未通过 ∧ 限制、暂停有关电话卡功能的，第11条第二句权限成立；二要件之一不成立的不成立。"
     scopeNote := "只核第11条第二句功能限制的二要件：“未按规定核验或者核验未通过”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否未按规定核验或者核验未通过，是否限制、暂停有关电话卡功能。"] },
   fun f =>
     f.failsVerificationOrNotVerifiedAccordingToRules.and
       f.restrictOrSuspendPhoneCardFunctions⟩

theorem art11_restrict_or_suspend_iff (f : FunctionRestrictionFacts) :
    art11RestrictOrSuspend.expected f = .established ↔
      (f.failsVerificationOrNotVerifiedAccordingToRules = .established ∧
        f.restrictOrSuspendPhoneCardFunctions = .established) := by
  unfold art11RestrictOrSuspend
  simp only [FactStatus.and_eq_established_iff]

theorem art11_restrict_or_suspend_negated_iff (f : FunctionRestrictionFacts) :
    art11RestrictOrSuspend.expected f = .negated ↔
      (f.failsVerificationOrNotVerifiedAccordingToRules = .negated ∨
        f.restrictOrSuspendPhoneCardFunctions = .negated) := by
  unfold art11RestrictOrSuspend
  simp only [FactStatus.and_eq_negated_iff]

theorem art11_restrict_or_suspend_edges :
    art11RestrictOrSuspend.expected ⟨.established, .established⟩ = .established ∧
    art11RestrictOrSuspend.expected ⟨.negated, .established⟩ = .negated ∧
    art11RestrictOrSuspend.expected ⟨.established, .negated⟩ = .negated ∧
    art11RestrictOrSuspend.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art11RealNameReverification.reading.source.provision.article.base,
        art11RealNameReverification.reading.source.provision.paragraph),
      (art11RestrictOrSuspend.reading.source.provision.article.base,
        art11RestrictOrSuspend.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(11, "1"), (11, "1")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.Reverification
