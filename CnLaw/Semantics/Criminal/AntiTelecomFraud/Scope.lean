import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第三条：地域与主体适用范围

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第三条：

打击治理在中华人民共和国境内实施的电信网络诈骗活动或者中华人民共和国公民在境外实施的电信网络诈骗活动，适用本法。

境外的组织、个人针对中华人民共和国境内实施电信网络诈骗活动的，或者为他人针对境内实施电信网络诈骗活动提供产品、服务等帮助的，依照本法有关规定处理和追究责任。

本模块核验第3条的两组要件：
第一款适用范围：在中华人民共和国境内实施的电信网络诈骗活动 ∨ 中华人民共和国公民在境外实施的电信网络诈骗活动 → 第3条第一款适用本法；
第二款境外主体责任：境外的组织、个人 ∧ 针对境内实施电信网络诈骗活动或者为他人针对境内实施电信网络诈骗活动提供产品、服务等帮助 → 第3条第二款依照本法有关规定处理和追究责任。
“在中华人民共和国境内实施”“中华人民共和国公民在境外实施”“境外的组织、个人”“提供产品、服务等帮助”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.Scope

open CnLaw CnLaw.Organization

/-! ## 一、第3条第一款：境内活动或者公民境外活动适用本法 -/

@[legal_model] structure ScopeFacts where
  /-- 在中华人民共和国境内实施的电信网络诈骗活动。 -/
  isTelecomFraudInPrc : FactStatus
  /-- 中华人民共和国公民在境外实施的电信网络诈骗活动。 -/
  isPrcCitizenTelecomFraudAbroad : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3ScopeWithinPrcOrCitizenAbroad :
    LegalModel (ScopeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 3 "1"
       "打击治理在中华人民共和国境内实施的电信网络诈骗活动或者中华人民共和国公民在境外实施的电信网络诈骗活动，适用本法。"
     methods := [.literal]
     conclusion := "在中华人民共和国境内实施的电信网络诈骗活动 ∨ 中华人民共和国公民在境外实施的电信网络诈骗活动的，第3条第一款适用本法；两类均不成立的不适用。"
     scopeNote := "只核第3条第一款适用范围的两类活动择一：“在中华人民共和国境内实施”“中华人民共和国公民在境外实施”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在中华人民共和国境内实施的电信网络诈骗活动，是否中华人民共和国公民在境外实施的电信网络诈骗活动。"] },
   fun f =>
     f.isTelecomFraudInPrc.or f.isPrcCitizenTelecomFraudAbroad⟩

theorem art3_scope_iff (f : ScopeFacts) :
    art3ScopeWithinPrcOrCitizenAbroad.expected f = .established ↔
      (f.isTelecomFraudInPrc = .established ∨
        f.isPrcCitizenTelecomFraudAbroad = .established) := by
  unfold art3ScopeWithinPrcOrCitizenAbroad
  simp only [FactStatus.or_eq_established_iff]

theorem art3_scope_negated_iff (f : ScopeFacts) :
    art3ScopeWithinPrcOrCitizenAbroad.expected f = .negated ↔
      (f.isTelecomFraudInPrc = .negated ∧
        f.isPrcCitizenTelecomFraudAbroad = .negated) := by
  unfold art3ScopeWithinPrcOrCitizenAbroad
  simp only [FactStatus.or_eq_negated_iff]

theorem art3_scope_edges :
    art3ScopeWithinPrcOrCitizenAbroad.expected ⟨.established, .negated⟩ = .established ∧
    art3ScopeWithinPrcOrCitizenAbroad.expected ⟨.negated, .established⟩ = .established ∧
    art3ScopeWithinPrcOrCitizenAbroad.expected ⟨.negated, .negated⟩ = .negated ∧
    art3ScopeWithinPrcOrCitizenAbroad.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

/-! ## 二、第3条第二款：境外组织、个人针对境内的责任 -/

@[legal_model] structure ForeignPartyLiabilityFacts where
  /-- 境外的组织、个人。 -/
  isForeignOrganizationOrIndividual : FactStatus
  /-- 针对中华人民共和国境内实施电信网络诈骗活动，或者为他人针对境内实施电信网络诈骗活动提供产品、服务等帮助。 -/
  targetsPrcOrProvidesHelpToPrcFraud : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3ForeignPartyLiability :
    LegalModel (ForeignPartyLiabilityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 3 "2"
       "境外的组织、个人针对中华人民共和国境内实施电信网络诈骗活动的，或者为他人针对境内实施电信网络诈骗活动提供产品、服务等帮助的，依照本法有关规定处理和追究责任。"
     methods := [.literal]
     conclusion := "境外的组织、个人 ∧ 针对境内实施电信网络诈骗活动或者为他人针对境内实施提供产品、服务等帮助的，第3条第二款依照本法有关规定处理和追究责任；二要件之一不成立的不成立。"
     scopeNote := "只核第3条第二款境外主体责任的二要件：“境外的组织、个人”“针对境内实施或者为他人针对境内实施提供产品、服务等帮助”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否境外的组织、个人，是否针对中华人民共和国境内实施电信网络诈骗活动，或者为他人针对境内实施电信网络诈骗活动提供产品、服务等帮助。"] },
   fun f =>
     f.isForeignOrganizationOrIndividual.and
       f.targetsPrcOrProvidesHelpToPrcFraud⟩

theorem art3_foreign_party_liability_iff (f : ForeignPartyLiabilityFacts) :
    art3ForeignPartyLiability.expected f = .established ↔
      (f.isForeignOrganizationOrIndividual = .established ∧
        f.targetsPrcOrProvidesHelpToPrcFraud = .established) := by
  unfold art3ForeignPartyLiability
  simp only [FactStatus.and_eq_established_iff]

theorem art3_foreign_party_liability_negated_iff (f : ForeignPartyLiabilityFacts) :
    art3ForeignPartyLiability.expected f = .negated ↔
      (f.isForeignOrganizationOrIndividual = .negated ∨
        f.targetsPrcOrProvidesHelpToPrcFraud = .negated) := by
  unfold art3ForeignPartyLiability
  simp only [FactStatus.and_eq_negated_iff]

theorem art3_foreign_party_liability_edges :
    art3ForeignPartyLiability.expected ⟨.established, .established⟩ = .established ∧
    art3ForeignPartyLiability.expected ⟨.negated, .established⟩ = .negated ∧
    art3ForeignPartyLiability.expected ⟨.established, .negated⟩ = .negated ∧
    art3ForeignPartyLiability.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art3ScopeWithinPrcOrCitizenAbroad.reading.source.provision.article.base,
        art3ScopeWithinPrcOrCitizenAbroad.reading.source.provision.paragraph),
      (art3ForeignPartyLiability.reading.source.provision.article.base,
        art3ForeignPartyLiability.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(3, "1"), (3, "2")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.Scope
