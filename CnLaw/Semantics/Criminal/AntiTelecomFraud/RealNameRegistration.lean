import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第九条：电话用户真实身份信息登记与代理商实名制管理

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第九条：

电信业务经营者应当依法全面落实电话用户真实身份信息登记制度。

基础电信企业和移动通信转售企业应当承担对代理商落实电话用户实名制管理责任，在协议中明确代理商实名制登记的责任和有关违约处置措施。

本模块核验第9条的两组要件：
实名登记：电信业务经营者 ∧ 依法全面落实电话用户真实身份信息登记制度 → 第9条第一款要求成立；
代理商管理：基础电信企业和移动通信转售企业 ∧ 承担对代理商落实电话用户实名制管理责任 ∧ 在协议中明确代理商实名制登记的责任和有关违约处置措施 → 第9条第二款要求成立。
“电信业务经营者”“电话用户真实身份信息登记制度”“基础电信企业和移动通信转售企业”“代理商”“违约处置措施”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.RealNameRegistration

open CnLaw CnLaw.Organization

/-! ## 一、第9条第一款：电话用户真实身份信息登记 -/

@[legal_model] structure RealNameRegistrationFacts where
  /-- 电信业务经营者。 -/
  isTelecomBusinessOperator : FactStatus
  /-- 依法全面落实电话用户真实身份信息登记制度。 -/
  comprehensivelyImplementsRealIdentityRegistration : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art9RealNameRegistration :
    LegalModel (RealNameRegistrationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 9 "1"
       "电信业务经营者应当依法全面落实电话用户真实身份信息登记制度。"
     methods := [.literal]
     conclusion := "电信业务经营者 ∧ 依法全面落实电话用户真实身份信息登记制度的，第9条第一款要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第9条第一款实名登记的二要件：“电信业务经营者”“电话用户真实身份信息登记制度”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否电信业务经营者，是否依法全面落实电话用户真实身份信息登记制度。"] },
   fun f =>
     f.isTelecomBusinessOperator.and f.comprehensivelyImplementsRealIdentityRegistration⟩

theorem art9_real_name_registration_iff (f : RealNameRegistrationFacts) :
    art9RealNameRegistration.expected f = .established ↔
      (f.isTelecomBusinessOperator = .established ∧
        f.comprehensivelyImplementsRealIdentityRegistration = .established) := by
  unfold art9RealNameRegistration
  simp only [FactStatus.and_eq_established_iff]

theorem art9_real_name_registration_negated_iff (f : RealNameRegistrationFacts) :
    art9RealNameRegistration.expected f = .negated ↔
      (f.isTelecomBusinessOperator = .negated ∨
        f.comprehensivelyImplementsRealIdentityRegistration = .negated) := by
  unfold art9RealNameRegistration
  simp only [FactStatus.and_eq_negated_iff]

theorem art9_real_name_registration_edges :
    art9RealNameRegistration.expected ⟨.established, .established⟩ = .established ∧
    art9RealNameRegistration.expected ⟨.negated, .established⟩ = .negated ∧
    art9RealNameRegistration.expected ⟨.established, .negated⟩ = .negated ∧
    art9RealNameRegistration.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第9条第二款：代理商实名制管理责任 -/

@[legal_model] structure AgentManagementFacts where
  /-- 基础电信企业和移动通信转售企业。 -/
  isBasicOrVirtualTelecomEnterprise : FactStatus
  /-- 承担对代理商落实电话用户实名制管理责任。 -/
  undertakesAgentRealNameManagementResponsibility : FactStatus
  /-- 在协议中明确代理商实名制登记的责任和有关违约处置措施。 -/
  specifiesAgentResponsibilityAndBreachMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art9AgentManagement :
    LegalModel (AgentManagementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 9 "2"
       "基础电信企业和移动通信转售企业应当承担对代理商落实电话用户实名制管理责任，在协议中明确代理商实名制登记的责任和有关违约处置措施。"
     methods := [.literal]
     conclusion := "属于基础电信企业或移动通信转售企业 ∧ 承担对代理商实名制管理责任 ∧ 在协议中明确代理商责任和违约处置措施的，第9条第二款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第9条第二款代理商管理的三要件：“基础电信企业和移动通信转售企业”“代理商实名制管理责任”“违约处置措施”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否基础电信企业和移动通信转售企业，是否承担对代理商落实电话用户实名制管理责任，是否在协议中明确代理商实名制登记的责任和有关违约处置措施。"] },
   fun f =>
     (f.isBasicOrVirtualTelecomEnterprise.and
        f.undertakesAgentRealNameManagementResponsibility).and
       f.specifiesAgentResponsibilityAndBreachMeasures⟩

theorem art9_agent_management_iff (f : AgentManagementFacts) :
    art9AgentManagement.expected f = .established ↔
      (f.isBasicOrVirtualTelecomEnterprise = .established ∧
        f.undertakesAgentRealNameManagementResponsibility = .established ∧
        f.specifiesAgentResponsibilityAndBreachMeasures = .established) := by
  unfold art9AgentManagement
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art9_agent_management_negated_iff (f : AgentManagementFacts) :
    art9AgentManagement.expected f = .negated ↔
      (f.isBasicOrVirtualTelecomEnterprise = .negated ∨
        f.undertakesAgentRealNameManagementResponsibility = .negated ∨
        f.specifiesAgentResponsibilityAndBreachMeasures = .negated) := by
  unfold art9AgentManagement
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art9_agent_management_edges :
    art9AgentManagement.expected ⟨.established, .established, .established⟩ = .established ∧
    art9AgentManagement.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art9AgentManagement.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art9AgentManagement.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art9AgentManagement.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art9RealNameRegistration.reading.source.provision.article.base,
        art9RealNameRegistration.reading.source.provision.paragraph),
      (art9AgentManagement.reading.source.provision.article.base,
        art9AgentManagement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(9, "1"), (9, "2")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.RealNameRegistration
