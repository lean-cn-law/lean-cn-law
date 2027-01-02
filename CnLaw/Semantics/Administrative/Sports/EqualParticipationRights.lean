import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第五条：公民平等参与体育活动的权利与特别保障

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第五条：

国家依法保障公民平等参与体育活动的权利，对未成年人、妇女、老年人、残疾人等参加体育活动的权利给予特别保障。

本模块核验第5条：国家依法保障公民平等参与体育活动的权利 ∧ 对未成年人、妇女、老年人、残疾人等参加体育活动的权利给予特别保障 → 第5条要求成立。
平等参与权与特别保障的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.EqualParticipationRights

open CnLaw CnLaw.Organization

@[legal_model] structure EqualParticipationRightsFacts where
  /-- 国家依法保障公民平等参与体育活动的权利。 -/
  guaranteesEqualRightToParticipate : FactStatus
  /-- 对未成年人、妇女、老年人、残疾人等参加体育活动的权利给予特别保障。 -/
  givesSpecialProtectionToSpecifiedGroups : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5EqualParticipationRights :
    LegalModel (EqualParticipationRightsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 5 "1"
       "国家依法保障公民平等参与体育活动的权利，对未成年人、妇女、老年人、残疾人等参加体育活动的权利给予特别保障。"
     methods := [.literal]
     conclusion := "国家依法保障公民平等参与体育活动的权利 ∧ 对未成年人、妇女、老年人、残疾人等参加体育活动的权利给予特别保障的，第5条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第5条两要件：“平等参与体育活动的权利”与“对特定群体参加体育活动的权利给予特别保障”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国家依法保障公民平等参与体育活动的权利，是否对未成年人、妇女、老年人、残疾人等参加体育活动的权利给予特别保障。"] },
   fun f =>
     f.guaranteesEqualRightToParticipate.and
       f.givesSpecialProtectionToSpecifiedGroups⟩

theorem art5_equal_participation_rights_iff (f : EqualParticipationRightsFacts) :
    art5EqualParticipationRights.expected f = .established ↔
      (f.guaranteesEqualRightToParticipate = .established ∧
        f.givesSpecialProtectionToSpecifiedGroups = .established) := by
  unfold art5EqualParticipationRights
  simp only [FactStatus.and_eq_established_iff]

theorem art5_equal_participation_rights_negated_iff (f : EqualParticipationRightsFacts) :
    art5EqualParticipationRights.expected f = .negated ↔
      (f.guaranteesEqualRightToParticipate = .negated ∨
        f.givesSpecialProtectionToSpecifiedGroups = .negated) := by
  unfold art5EqualParticipationRights
  simp only [FactStatus.and_eq_negated_iff]

theorem art5_equal_participation_rights_edges :
    art5EqualParticipationRights.expected ⟨.established, .established⟩ = .established ∧
    art5EqualParticipationRights.expected ⟨.negated, .established⟩ = .negated ∧
    art5EqualParticipationRights.expected ⟨.established, .negated⟩ = .negated ∧
    art5EqualParticipationRights.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art5EqualParticipationRights.reading.source.provision.article.base,
        art5EqualParticipationRights.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(5, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.EqualParticipationRights
