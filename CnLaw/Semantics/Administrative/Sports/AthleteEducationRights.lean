import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第四十四条：运动员文化教育权利与义务教育保障

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第四十四条：

国家依法保障运动员接受文化教育的权利。

体育行政部门、教育行政部门应当保障处于义务教育阶段的运动员完成义务教育。

本模块核验第44条：国家依法保障运动员接受文化教育的权利 ∧ 体育、教育行政部门保障处于义务教育阶段的运动员完成义务教育 → 第44条要求成立。
各项保障的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.AthleteEducationRights

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 44, "1"⟩
  quotation := "国家依法保障运动员接受文化教育的权利。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 44, "2"⟩
  quotation := "体育行政部门、教育行政部门应当保障处于义务教育阶段的运动员完成义务教育。"

@[legal_model] structure AthleteEducationRightsFacts where
  /-- 国家依法保障运动员接受文化教育的权利。 -/
  stateGuaranteesAthletesRightToCulturalEducation : FactStatus
  /-- 体育、教育行政部门保障处于义务教育阶段的运动员完成义务教育。 -/
  departmentsEnsureCompulsoryEducationForAthletes : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art44AthleteEducationRights :
    LegalModel (AthleteEducationRightsFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定体育、教育行政部门保障处于义务教育阶段的运动员完成义务教育。"⟩]
     conclusion := "国家依法保障运动员接受文化教育的权利 ∧ 体育、教育行政部门保障处于义务教育阶段的运动员完成义务教育的，第44条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第44条两要件：文化教育权利与义务教育保障的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国家依法保障运动员接受文化教育的权利，是否体育、教育行政部门保障处于义务教育阶段的运动员完成义务教育。"] },
   fun f =>
     f.stateGuaranteesAthletesRightToCulturalEducation.and
       f.departmentsEnsureCompulsoryEducationForAthletes⟩

theorem art44_athlete_education_rights_iff (f : AthleteEducationRightsFacts) :
    art44AthleteEducationRights.expected f = .established ↔
      (f.stateGuaranteesAthletesRightToCulturalEducation = .established ∧
        f.departmentsEnsureCompulsoryEducationForAthletes = .established) := by
  unfold art44AthleteEducationRights
  simp only [FactStatus.and_eq_established_iff]

theorem art44_athlete_education_rights_negated_iff (f : AthleteEducationRightsFacts) :
    art44AthleteEducationRights.expected f = .negated ↔
      (f.stateGuaranteesAthletesRightToCulturalEducation = .negated ∨
        f.departmentsEnsureCompulsoryEducationForAthletes = .negated) := by
  unfold art44AthleteEducationRights
  simp only [FactStatus.and_eq_negated_iff]

theorem art44_athlete_education_rights_edges :
    art44AthleteEducationRights.expected ⟨.established, .established⟩ = .established ∧
    art44AthleteEducationRights.expected ⟨.negated, .established⟩ = .negated ∧
    art44AthleteEducationRights.expected ⟨.established, .negated⟩ = .negated ∧
    art44AthleteEducationRights.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision article and paragraph"]
theorem art44_supporting_provision :
    paragraph2Text.provision.article.base = 44 ∧
      paragraph2Text.provision.paragraph = "2" := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art44AthleteEducationRights.reading.source.provision.article.base,
        art44AthleteEducationRights.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(44, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.AthleteEducationRights
