import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第一百一十七条：运动员违规使用兴奋剂的处理

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第一百一十七条：

运动员违规使用兴奋剂的，由有关体育社会组织、运动员管理单位、体育赛事活动组织者作出取消参赛资格、取消比赛成绩或者禁赛等处理。

本模块核验第117条：运动员违规使用兴奋剂 ∧ 由有关体育社会组织、运动员管理单位、体育赛事活动组织者作出处理 ∧ 处理为取消参赛资格、取消比赛成绩或者禁赛等 → 第117条要求成立。
违规与处理措施的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.AthleteDopingSanction

open CnLaw CnLaw.Organization

@[legal_model] structure AthleteDopingSanctionFacts where
  /-- 运动员违规使用兴奋剂。 -/
  athleteViolatesAntiDopingProhibition : FactStatus
  /-- 由有关体育社会组织、运动员管理单位、体育赛事活动组织者作出处理。 -/
  handledBySocialOrgManagementUnitOrOrganizer : FactStatus
  /-- 作出取消参赛资格、取消比赛成绩或者禁赛等处理。 -/
  measuresIncludeDisqualificationCancellationOrSuspension : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art117AthleteDopingSanction :
    LegalModel (AthleteDopingSanctionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 117 "1"
       "运动员违规使用兴奋剂的，由有关体育社会组织、运动员管理单位、体育赛事活动组织者作出取消参赛资格、取消比赛成绩或者禁赛等处理。"
     methods := [.literal]
     conclusion := "运动员违规使用兴奋剂 ∧ 由体育社会组织、管理单位或赛事组织者作出处理 ∧ 处理为取消参赛资格、取消比赛成绩或者禁赛等的，第117条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第117条三要件：违规使用兴奋剂与处理措施的认定由外部事实或有权解释核定；“等”为开放式列举。"
     externalFacts := ["是否运动员违规使用兴奋剂，是否由有关体育社会组织、运动员管理单位、体育赛事活动组织者作出处理，是否作出取消参赛资格、取消比赛成绩或者禁赛等处理。"] },
   fun f =>
     (f.athleteViolatesAntiDopingProhibition.and
        f.handledBySocialOrgManagementUnitOrOrganizer).and
        f.measuresIncludeDisqualificationCancellationOrSuspension⟩

theorem art117_athlete_doping_sanction_iff (f : AthleteDopingSanctionFacts) :
    art117AthleteDopingSanction.expected f = .established ↔
      (f.athleteViolatesAntiDopingProhibition = .established ∧
        f.handledBySocialOrgManagementUnitOrOrganizer = .established ∧
        f.measuresIncludeDisqualificationCancellationOrSuspension = .established) := by
  unfold art117AthleteDopingSanction
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art117_athlete_doping_sanction_negated_iff (f : AthleteDopingSanctionFacts) :
    art117AthleteDopingSanction.expected f = .negated ↔
      (f.athleteViolatesAntiDopingProhibition = .negated ∨
        f.handledBySocialOrgManagementUnitOrOrganizer = .negated ∨
        f.measuresIncludeDisqualificationCancellationOrSuspension = .negated) := by
  unfold art117AthleteDopingSanction
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art117_athlete_doping_sanction_edges :
    art117AthleteDopingSanction.expected ⟨.established, .established, .established⟩ = .established ∧
    art117AthleteDopingSanction.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art117AthleteDopingSanction.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art117AthleteDopingSanction.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art117AthleteDopingSanction.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art117AthleteDopingSanction.reading.source.provision.article.base,
        art117AthleteDopingSanction.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(117, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.AthleteDopingSanction
