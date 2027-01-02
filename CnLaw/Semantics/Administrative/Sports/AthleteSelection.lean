import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第四十九条：运动员和运动队的选拔与组建

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第四十九条：

代表国家和地方参加国际、国内重大体育赛事的运动员和运动队，应当按照公开、公平、择优的原则选拔和组建。

运动员选拔和运动队组建办法由国务院体育行政部门规定。

本模块核验第49条：代表国家和地方参加国际、国内重大体育赛事的运动员和运动队按照公开、公平、择优原则选拔和组建 ∧ 国务院体育行政部门规定运动员选拔和运动队组建办法 → 第49条要求成立。
各项要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.AthleteSelection

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 49, "1"⟩
  quotation := "代表国家和地方参加国际、国内重大体育赛事的运动员和运动队，应当按照公开、公平、择优的原则选拔和组建。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 49, "2"⟩
  quotation := "运动员选拔和运动队组建办法由国务院体育行政部门规定。"

@[legal_model] structure AthleteSelectionFacts where
  /-- 按照公开、公平、择优的原则选拔和组建运动员和运动队。 -/
  selectsAndFormsAthletesAndTeamsByOpenFairMeritPrinciples : FactStatus
  /-- 国务院体育行政部门规定运动员选拔和运动队组建办法。 -/
  stateCouncilSportsDepartmentPrescribesSelectionAndFormationMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art49AthleteSelection :
    LegalModel (AthleteSelectionFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定运动员选拔和运动队组建办法由国务院体育行政部门规定。"⟩]
     conclusion := "按照公开、公平、择优原则选拔和组建运动员和运动队 ∧ 国务院体育行政部门规定选拔组建办法的，第49条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第49条两要件：公开、公平、择优原则及选拔组建办法的认定由外部事实或有权解释核定。"
     externalFacts := ["是否按照公开、公平、择优原则选拔和组建运动员和运动队，是否国务院体育行政部门规定运动员选拔和运动队组建办法。"] },
   fun f =>
     f.selectsAndFormsAthletesAndTeamsByOpenFairMeritPrinciples.and
       f.stateCouncilSportsDepartmentPrescribesSelectionAndFormationMeasures⟩

theorem art49_athlete_selection_iff (f : AthleteSelectionFacts) :
    art49AthleteSelection.expected f = .established ↔
      (f.selectsAndFormsAthletesAndTeamsByOpenFairMeritPrinciples = .established ∧
        f.stateCouncilSportsDepartmentPrescribesSelectionAndFormationMeasures = .established) := by
  unfold art49AthleteSelection
  simp only [FactStatus.and_eq_established_iff]

theorem art49_athlete_selection_negated_iff (f : AthleteSelectionFacts) :
    art49AthleteSelection.expected f = .negated ↔
      (f.selectsAndFormsAthletesAndTeamsByOpenFairMeritPrinciples = .negated ∨
        f.stateCouncilSportsDepartmentPrescribesSelectionAndFormationMeasures = .negated) := by
  unfold art49AthleteSelection
  simp only [FactStatus.and_eq_negated_iff]

theorem art49_athlete_selection_edges :
    art49AthleteSelection.expected ⟨.established, .established⟩ = .established ∧
    art49AthleteSelection.expected ⟨.negated, .established⟩ = .negated ∧
    art49AthleteSelection.expected ⟨.established, .negated⟩ = .negated ∧
    art49AthleteSelection.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision article and paragraph"]
theorem art49_supporting_provision :
    paragraph2Text.provision.article.base = 49 ∧
      paragraph2Text.provision.paragraph = "2" := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art49AthleteSelection.reading.source.provision.article.base,
        art49AthleteSelection.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(49, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.AthleteSelection
