import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第二十一条：单位和群团组织组织全民健身活动

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第二十一条：

国家机关、企业事业单位和工会、共产主义青年团、妇女联合会、残疾人联合会等群团组织应当根据各自特点，组织开展日常体育锻炼和各级各类体育运动会等全民健身活动。

本模块核验第21条：国家机关、企业事业单位和工会、共产主义青年团、妇女联合会、残疾人联合会等群团组织 ∧ 根据各自特点 ∧ 组织开展日常体育锻炼和各级各类体育运动会等全民健身活动 → 第21条要求成立。
主体范围、各自特点及活动形式的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.OrganizedFitnessActivities

open CnLaw CnLaw.Organization

@[legal_model] structure OrganizedFitnessActivitiesFacts where
  /-- 国家机关、企业事业单位和工会、共产主义青年团、妇女联合会、残疾人联合会等群团组织。 -/
  isDesignatedOrganization : FactStatus
  /-- 根据各自特点。 -/
  accordingToOwnCharacteristics : FactStatus
  /-- 组织开展日常体育锻炼和各级各类体育运动会等全民健身活动。 -/
  organizesDailyExerciseAndSportsMeets : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21OrganizedFitnessActivities :
    LegalModel (OrganizedFitnessActivitiesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 21 "1"
       "国家机关、企业事业单位和工会、共产主义青年团、妇女联合会、残疾人联合会等群团组织应当根据各自特点，组织开展日常体育锻炼和各级各类体育运动会等全民健身活动。"
     methods := [.literal]
     conclusion := "属于国家机关、企业事业单位或工会、共产主义青年团、妇女联合会、残疾人联合会等群团组织 ∧ 根据各自特点 ∧ 组织开展日常体育锻炼和各级各类体育运动会等全民健身活动的，第21条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第21条三要件：主体范围、各自特点及活动形式的认定由外部事实或有权解释核定；“等”为开放式列举。"
     externalFacts := ["是否属于国家机关、企业事业单位或相关群团组织，是否根据各自特点，是否组织开展日常体育锻炼和各级各类体育运动会等全民健身活动。"] },
   fun f =>
     (f.isDesignatedOrganization.and
        f.accordingToOwnCharacteristics).and
        f.organizesDailyExerciseAndSportsMeets⟩

theorem art21_organized_fitness_activities_iff (f : OrganizedFitnessActivitiesFacts) :
    art21OrganizedFitnessActivities.expected f = .established ↔
      (f.isDesignatedOrganization = .established ∧
        f.accordingToOwnCharacteristics = .established ∧
        f.organizesDailyExerciseAndSportsMeets = .established) := by
  unfold art21OrganizedFitnessActivities
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art21_organized_fitness_activities_negated_iff (f : OrganizedFitnessActivitiesFacts) :
    art21OrganizedFitnessActivities.expected f = .negated ↔
      (f.isDesignatedOrganization = .negated ∨
        f.accordingToOwnCharacteristics = .negated ∨
        f.organizesDailyExerciseAndSportsMeets = .negated) := by
  unfold art21OrganizedFitnessActivities
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art21_organized_fitness_activities_edges :
    art21OrganizedFitnessActivities.expected ⟨.established, .established, .established⟩ = .established ∧
    art21OrganizedFitnessActivities.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art21OrganizedFitnessActivities.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art21OrganizedFitnessActivities.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art21OrganizedFitnessActivities.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art21OrganizedFitnessActivities.reading.source.provision.article.base,
        art21OrganizedFitnessActivities.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(21, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.OrganizedFitnessActivities
