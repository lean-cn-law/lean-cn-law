import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第三十四条：幼儿园体育活动

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第三十四条：

幼儿园应当为学前儿童提供适宜的室内外活动场地和体育设施、器材，开展符合学前儿童特点的体育活动。

本模块核验第34条：幼儿园为学前儿童提供适宜的室内外活动场地和体育设施、器材 ∧ 开展符合学前儿童特点的体育活动 → 第34条要求成立。
适宜性与符合特点的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.KindergartenSportsActivities

open CnLaw CnLaw.Organization

@[legal_model] structure KindergartenSportsActivitiesFacts where
  /-- 幼儿园为学前儿童提供适宜的室内外活动场地和体育设施、器材。 -/
  kindergartensProvideSuitableVenuesFacilitiesAndEquipment : FactStatus
  /-- 开展符合学前儿童特点的体育活动。 -/
  carryOutSportsActivitiesSuitedToPreschoolCharacteristics : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art34KindergartenSportsActivities :
    LegalModel (KindergartenSportsActivitiesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 34 "1"
       "幼儿园应当为学前儿童提供适宜的室内外活动场地和体育设施、器材，开展符合学前儿童特点的体育活动。"
     methods := [.literal]
     conclusion := "幼儿园为学前儿童提供适宜的室内外活动场地和体育设施、器材 ∧ 开展符合学前儿童特点的体育活动的，第34条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第34条两要件：场地设施器材是否适宜及活动是否符合学前儿童特点的认定由外部事实或有权解释核定。"
     externalFacts := ["是否幼儿园为学前儿童提供适宜的室内外活动场地和体育设施、器材，是否开展符合学前儿童特点的体育活动。"] },
   fun f =>
     f.kindergartensProvideSuitableVenuesFacilitiesAndEquipment.and
       f.carryOutSportsActivitiesSuitedToPreschoolCharacteristics⟩

theorem art34_kindergarten_sports_activities_iff (f : KindergartenSportsActivitiesFacts) :
    art34KindergartenSportsActivities.expected f = .established ↔
      (f.kindergartensProvideSuitableVenuesFacilitiesAndEquipment = .established ∧
        f.carryOutSportsActivitiesSuitedToPreschoolCharacteristics = .established) := by
  unfold art34KindergartenSportsActivities
  simp only [FactStatus.and_eq_established_iff]

theorem art34_kindergarten_sports_activities_negated_iff (f : KindergartenSportsActivitiesFacts) :
    art34KindergartenSportsActivities.expected f = .negated ↔
      (f.kindergartensProvideSuitableVenuesFacilitiesAndEquipment = .negated ∨
        f.carryOutSportsActivitiesSuitedToPreschoolCharacteristics = .negated) := by
  unfold art34KindergartenSportsActivities
  simp only [FactStatus.and_eq_negated_iff]

theorem art34_kindergarten_sports_activities_edges :
    art34KindergartenSportsActivities.expected ⟨.established, .established⟩ = .established ∧
    art34KindergartenSportsActivities.expected ⟨.negated, .established⟩ = .negated ∧
    art34KindergartenSportsActivities.expected ⟨.established, .negated⟩ = .negated ∧
    art34KindergartenSportsActivities.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art34KindergartenSportsActivities.reading.source.provision.article.base,
        art34KindergartenSportsActivities.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(34, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.KindergartenSportsActivities
