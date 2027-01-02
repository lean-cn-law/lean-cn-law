import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第二十二条：社区组织开展全民健身活动

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第二十二条：

居民委员会、村民委员会以及其他社区组织应当结合实际，组织开展全民健身活动。

本模块核验第22条：居民委员会、村民委员会以及其他社区组织 ∧ 结合实际 ∧ 组织开展全民健身活动 → 第22条要求成立。
主体范围与结合实际的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.CommunityFitnessActivities

open CnLaw CnLaw.Organization

@[legal_model] structure CommunityFitnessActivitiesFacts where
  /-- 居民委员会、村民委员会以及其他社区组织。 -/
  isCommunityOrganization : FactStatus
  /-- 结合实际。 -/
  accordingToActualConditions : FactStatus
  /-- 组织开展全民健身活动。 -/
  organizesNationalFitnessActivities : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22CommunityFitnessActivities :
    LegalModel (CommunityFitnessActivitiesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 22 "1"
       "居民委员会、村民委员会以及其他社区组织应当结合实际，组织开展全民健身活动。"
     methods := [.literal]
     conclusion := "居民委员会、村民委员会以及其他社区组织 ∧ 结合实际 ∧ 组织开展全民健身活动的，第22条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第22条三要件：社区组织范围与结合实际的认定由外部事实或有权解释核定。"
     externalFacts := ["是否居民委员会、村民委员会以及其他社区组织，是否结合实际，是否组织开展全民健身活动。"] },
   fun f =>
     (f.isCommunityOrganization.and
        f.accordingToActualConditions).and
        f.organizesNationalFitnessActivities⟩

theorem art22_community_fitness_activities_iff (f : CommunityFitnessActivitiesFacts) :
    art22CommunityFitnessActivities.expected f = .established ↔
      (f.isCommunityOrganization = .established ∧
        f.accordingToActualConditions = .established ∧
        f.organizesNationalFitnessActivities = .established) := by
  unfold art22CommunityFitnessActivities
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art22_community_fitness_activities_negated_iff (f : CommunityFitnessActivitiesFacts) :
    art22CommunityFitnessActivities.expected f = .negated ↔
      (f.isCommunityOrganization = .negated ∨
        f.accordingToActualConditions = .negated ∨
        f.organizesNationalFitnessActivities = .negated) := by
  unfold art22CommunityFitnessActivities
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art22_community_fitness_activities_edges :
    art22CommunityFitnessActivities.expected ⟨.established, .established, .established⟩ = .established ∧
    art22CommunityFitnessActivities.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art22CommunityFitnessActivities.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art22CommunityFitnessActivities.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art22CommunityFitnessActivities.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art22CommunityFitnessActivities.reading.source.provision.article.base,
        art22CommunityFitnessActivities.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(22, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.CommunityFitnessActivities
