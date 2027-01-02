import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第十九条：社会体育指导员制度

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第十九条：

国家实行社会体育指导员制度。社会体育指导员对全民健身活动进行指导。

社会体育指导员管理办法由国务院体育行政部门规定。

本模块核验第19条：实行社会体育指导员制度 ∧ 社会体育指导员对全民健身活动进行指导 ∧ 国务院体育行政部门规定社会体育指导员管理办法 → 第19条要求成立。
各项要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SocialSportsInstructors

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 19, "1"⟩
  quotation := "国家实行社会体育指导员制度。社会体育指导员对全民健身活动进行指导。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 19, "2"⟩
  quotation := "社会体育指导员管理办法由国务院体育行政部门规定。"

@[legal_model] structure SocialSportsInstructorsFacts where
  /-- 国家实行社会体育指导员制度。 -/
  implementsSocialSportsInstructorSystem : FactStatus
  /-- 社会体育指导员对全民健身活动进行指导。 -/
  socialSportsInstructorsGuideNationalFitnessActivities : FactStatus
  /-- 国务院体育行政部门规定社会体育指导员管理办法。 -/
  stateCouncilSportsDepartmentPrescribesManagementMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19SocialSportsInstructors :
    LegalModel (SocialSportsInstructorsFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定社会体育指导员管理办法由国务院体育行政部门规定。"⟩]
     conclusion := "实行社会体育指导员制度 ∧ 社会体育指导员对全民健身活动进行指导 ∧ 国务院体育行政部门规定社会体育指导员管理办法的，第19条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第19条三要件：社会体育指导员资格、指导活动及管理办法的认定由外部事实或有权解释核定。"
     externalFacts := ["是否实行社会体育指导员制度，是否社会体育指导员对全民健身活动进行指导，是否国务院体育行政部门规定社会体育指导员管理办法。"] },
   fun f =>
     (f.implementsSocialSportsInstructorSystem.and
        f.socialSportsInstructorsGuideNationalFitnessActivities).and
        f.stateCouncilSportsDepartmentPrescribesManagementMeasures⟩

theorem art19_social_sports_instructors_iff (f : SocialSportsInstructorsFacts) :
    art19SocialSportsInstructors.expected f = .established ↔
      (f.implementsSocialSportsInstructorSystem = .established ∧
        f.socialSportsInstructorsGuideNationalFitnessActivities = .established ∧
        f.stateCouncilSportsDepartmentPrescribesManagementMeasures = .established) := by
  unfold art19SocialSportsInstructors
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art19_social_sports_instructors_negated_iff (f : SocialSportsInstructorsFacts) :
    art19SocialSportsInstructors.expected f = .negated ↔
      (f.implementsSocialSportsInstructorSystem = .negated ∨
        f.socialSportsInstructorsGuideNationalFitnessActivities = .negated ∨
        f.stateCouncilSportsDepartmentPrescribesManagementMeasures = .negated) := by
  unfold art19SocialSportsInstructors
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art19_social_sports_instructors_edges :
    art19SocialSportsInstructors.expected ⟨.established, .established, .established⟩ = .established ∧
    art19SocialSportsInstructors.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art19SocialSportsInstructors.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art19SocialSportsInstructors.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art19SocialSportsInstructors.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision article and paragraph"]
theorem art19_supporting_provision :
    paragraph2Text.provision.article.base = 19 ∧
      paragraph2Text.provision.paragraph = "2" := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art19SocialSportsInstructors.reading.source.provision.article.base,
        art19SocialSportsInstructors.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(19, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SocialSportsInstructors
