import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国黑土地保护法》第二十三条：用养结合与保护效果导向的激励政策

现行《中华人民共和国黑土地保护法》（`cn_07_021`，2022-06-24 通过，2022-08-01 施行）第二十三条：

国家实行用养结合、保护效果导向的激励政策，对采取黑土地保护和治理修复措施的农业生产经营者按照国家有关规定给予奖励补助。

本模块核验第23条四项要求：用养结合、保护效果导向、实行激励政策、对采取保护治理修复措施的农业生产经营者按国家规定给予奖励补助。
本模块不认定立法缺陷；激励政策、保护效果、奖励补助及措施的认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.BlackSoil.IncentivePolicy

open CnLaw CnLaw.Organization

@[legal_model] structure Art23Facts where
  /-- 实行用养结合的激励政策要求。 -/
  combinesUtilizationWithNurturing : FactStatus
  /-- 实行保护效果导向。 -/
  protectionEffectOriented : FactStatus
  /-- 实行激励政策。 -/
  implementsIncentivePolicy : FactStatus
  /-- 对采取黑土地保护和治理修复措施的农业生产经营者按国家规定给予奖励补助。 -/
  grantsRewardsAndSubsidiesToAgriculturalOperatorsAdoptingProtectionGovernanceAndRestorationMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art23 :
    LegalModel (Art23Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 23 "1"
       "国家实行用养结合、保护效果导向的激励政策，对采取黑土地保护和治理修复措施的农业生产经营者按照国家有关规定给予奖励补助。"
     methods := [.literal]
     conclusion := "第23条四项要求全部成立的，第23条要求成立；任一项不成立的不成立。"
     scopeNote := "只核第23条四项要求：用养结合、保护效果导向、激励政策及奖励补助的认定由外部事实或有权解释核定；“农业生产经营者”“保护效果”及“国家有关规定”的具体范围由有权解释核定。"
     externalFacts := ["是否实行用养结合", "是否实行保护效果导向", "是否实行激励政策", "是否对采取黑土地保护和治理修复措施的农业生产经营者按国家有关规定给予奖励补助"] },
   fun f =>
     (f.combinesUtilizationWithNurturing.and
        f.protectionEffectOriented).and
        (f.implementsIncentivePolicy.and
          f.grantsRewardsAndSubsidiesToAgriculturalOperatorsAdoptingProtectionGovernanceAndRestorationMeasures)⟩

theorem art23_iff (f : Art23Facts) :
    art23.expected f = .established ↔
      (f.combinesUtilizationWithNurturing = .established ∧
        f.protectionEffectOriented = .established ∧
        f.implementsIncentivePolicy = .established ∧
        f.grantsRewardsAndSubsidiesToAgriculturalOperatorsAdoptingProtectionGovernanceAndRestorationMeasures = .established) := by
  unfold art23
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art23_negated_iff (f : Art23Facts) :
    art23.expected f = .negated ↔
      (f.combinesUtilizationWithNurturing = .negated ∨
        f.protectionEffectOriented = .negated ∨
        f.implementsIncentivePolicy = .negated ∨
        f.grantsRewardsAndSubsidiesToAgriculturalOperatorsAdoptingProtectionGovernanceAndRestorationMeasures = .negated) := by
  unfold art23
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art23_edges :
    art23.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art23.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art23.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art23.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art23.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art23.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art23.reading.source.provision.article.base,
      art23.reading.source.provision.paragraph) = (23, "1") := rfl

end CnLaw.Semantics.BlackSoil.IncentivePolicy
