import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第一条：立法目的

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第一条：

为了预防、遏制和惩治电信网络诈骗活动，加强反电信网络诈骗工作，保护公民和组织的合法权益，维护社会稳定和国家安全，根据宪法，制定本法。

本模块核验第1条立法目的组合：预防、遏制和惩治电信网络诈骗活动 ∧ 加强反电信网络诈骗工作 ∧ 保护公民和组织的合法权益 ∧ 维护社会稳定和国家安全 → 第1条立法目的组合成立。
上述各立法目的的具体内涵与衡量标准的认定，不在本模型。

本模块不认定立法缺陷。上述概念与各目的实现程度的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.Purpose

open CnLaw CnLaw.Organization

@[legal_model] structure PurposeFacts where
  /-- 预防、遏制和惩治电信网络诈骗活动。 -/
  preventsContainsPunishesFraud : FactStatus
  /-- 加强反电信网络诈骗工作。 -/
  strengthensAntiFraudWork : FactStatus
  /-- 保护公民和组织的合法权益。 -/
  protectsCitizensAndOrganizationsRights : FactStatus
  /-- 维护社会稳定和国家安全。 -/
  maintainsSocialStabilityAndNationalSecurity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1LegislativePurpose :
    LegalModel (PurposeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 1 "1"
       "为了预防、遏制和惩治电信网络诈骗活动，加强反电信网络诈骗工作，保护公民和组织的合法权益，维护社会稳定和国家安全，根据宪法，制定本法。"
     methods := [.literal]
     conclusion := "预防、遏制和惩治电信网络诈骗活动 ∧ 加强反电信网络诈骗工作 ∧ 保护公民和组织的合法权益 ∧ 维护社会稳定和国家安全 → 第1条立法目的组合成立；四要件之一不成立的不成立。"
     scopeNote := "只核第1条立法目的组合的四要件：各目的的实现程度与衡量由外部事实或有权解释核定。"
     externalFacts := ["是否预防、遏制和惩治电信网络诈骗活动，是否加强反电信网络诈骗工作，是否保护公民和组织的合法权益，是否维护社会稳定和国家安全。"] },
   fun f =>
     ((f.preventsContainsPunishesFraud.and f.strengthensAntiFraudWork).and
        f.protectsCitizensAndOrganizationsRights).and
     f.maintainsSocialStabilityAndNationalSecurity⟩

theorem art1_legislative_purpose_iff (f : PurposeFacts) :
    art1LegislativePurpose.expected f = .established ↔
      (f.preventsContainsPunishesFraud = .established ∧
        f.strengthensAntiFraudWork = .established ∧
        f.protectsCitizensAndOrganizationsRights = .established ∧
        f.maintainsSocialStabilityAndNationalSecurity = .established) := by
  unfold art1LegislativePurpose
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_legislative_purpose_negated_iff (f : PurposeFacts) :
    art1LegislativePurpose.expected f = .negated ↔
      (f.preventsContainsPunishesFraud = .negated ∨
        f.strengthensAntiFraudWork = .negated ∨
        f.protectsCitizensAndOrganizationsRights = .negated ∨
        f.maintainsSocialStabilityAndNationalSecurity = .negated) := by
  unfold art1LegislativePurpose
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art1_legislative_purpose_edges :
    art1LegislativePurpose.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art1LegislativePurpose.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art1LegislativePurpose.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art1LegislativePurpose.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art1LegislativePurpose.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art1LegislativePurpose.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art1LegislativePurpose.reading.source.provision.article.base,
        art1LegislativePurpose.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(1, "1")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.Purpose
