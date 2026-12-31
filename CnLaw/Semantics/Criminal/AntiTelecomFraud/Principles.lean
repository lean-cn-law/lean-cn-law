import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第四条：反电信网络诈骗工作的基本原则

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第四条：

反电信网络诈骗工作坚持以人民为中心，统筹发展和安全；坚持系统观念、法治思维，注重源头治理、综合治理；坚持齐抓共管、群防群治，全面落实打防管控各项措施，加强社会宣传教育防范；坚持精准防治，保障正常生产经营活动和群众生活便利。

本模块核验第4条四项原则要求的组合：以人民为中心、统筹发展和安全 ∧ 系统观念、法治思维、源头治理、综合治理 ∧ 齐抓共管、群防群治、落实打防管控措施、加强社会宣传教育防范 ∧ 精准防治、保障正常生产经营活动和群众生活便利 → 第4条原则组合成立。
上述各原则的具体内涵与衡量标准的认定，不在本模型。

本模块不认定立法缺陷。上述原则内涵及各“措施”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.Principles

open CnLaw CnLaw.Organization

@[legal_model] structure PrinciplesFacts where
  /-- 坚持以人民为中心，统筹发展和安全。 -/
  peopleCenteredAndCoordinatingDevelopmentAndSecurity : FactStatus
  /-- 坚持系统观念、法治思维，注重源头治理、综合治理。 -/
  systemicRuleOfLawAndSourceComprehensiveGovernance : FactStatus
  /-- 坚持齐抓共管、群防群治，全面落实打防管控各项措施，加强社会宣传教育防范。 -/
  jointManagementMassPreventionAndPublicEducation : FactStatus
  /-- 坚持精准防治，保障正常生产经营活动和群众生活便利。 -/
  precisePreventionAndSafeguardingProductionAndConvenience : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4Principles :
    LegalModel (PrinciplesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 4 "1"
       "反电信网络诈骗工作坚持以人民为中心，统筹发展和安全；坚持系统观念、法治思维，注重源头治理、综合治理；坚持齐抓共管、群防群治，全面落实打防管控各项措施，加强社会宣传教育防范；坚持精准防治，保障正常生产经营活动和群众生活便利。"
     methods := [.literal]
     conclusion := "四项原则要求全部成立的，第4条原则组合成立；四要件之一不成立的不成立。"
     scopeNote := "只核第4条四项原则要求的组合：各原则的具体内涵与衡量标准由外部事实或有权解释核定。"
     externalFacts := ["是否坚持以人民为中心，统筹发展和安全；是否坚持系统观念、法治思维，注重源头治理、综合治理；是否坚持齐抓共管、群防群治，全面落实打防管控各项措施，加强社会宣传教育防范；是否坚持精准防治，保障正常生产经营活动和群众生活便利。"] },
   fun f =>
     ((f.peopleCenteredAndCoordinatingDevelopmentAndSecurity.and
        f.systemicRuleOfLawAndSourceComprehensiveGovernance).and
       f.jointManagementMassPreventionAndPublicEducation).and
     f.precisePreventionAndSafeguardingProductionAndConvenience⟩

theorem art4_principles_iff (f : PrinciplesFacts) :
    art4Principles.expected f = .established ↔
      (f.peopleCenteredAndCoordinatingDevelopmentAndSecurity = .established ∧
        f.systemicRuleOfLawAndSourceComprehensiveGovernance = .established ∧
        f.jointManagementMassPreventionAndPublicEducation = .established ∧
        f.precisePreventionAndSafeguardingProductionAndConvenience = .established) := by
  unfold art4Principles
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art4_principles_negated_iff (f : PrinciplesFacts) :
    art4Principles.expected f = .negated ↔
      (f.peopleCenteredAndCoordinatingDevelopmentAndSecurity = .negated ∨
        f.systemicRuleOfLawAndSourceComprehensiveGovernance = .negated ∨
        f.jointManagementMassPreventionAndPublicEducation = .negated ∨
        f.precisePreventionAndSafeguardingProductionAndConvenience = .negated) := by
  unfold art4Principles
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art4_principles_edges :
    art4Principles.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art4Principles.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art4Principles.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art4Principles.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art4Principles.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art4Principles.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art4Principles.reading.source.provision.article.base,
        art4Principles.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(4, "1")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.Principles
