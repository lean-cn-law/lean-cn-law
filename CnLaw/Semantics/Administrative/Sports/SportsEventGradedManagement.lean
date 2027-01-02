import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第五十条：体育赛事活动分级分类管理

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第五十条：

国家对体育赛事活动实行分级分类管理，具体办法由国务院体育行政部门规定。

本模块核验第50条：国家对体育赛事活动实行分级分类管理 ∧ 国务院体育行政部门规定具体办法 → 第50条要求成立。
分级分类与具体办法的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SportsEventGradedManagement

open CnLaw CnLaw.Organization

@[legal_model] structure SportsEventGradedManagementFacts where
  /-- 国家对体育赛事活动实行分级分类管理。 -/
  stateImplementsGradedClassifiedManagementOfSportsEvents : FactStatus
  /-- 国务院体育行政部门规定具体办法。 -/
  stateCouncilSportsDepartmentPrescribesMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art50SportsEventGradedManagement :
    LegalModel (SportsEventGradedManagementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 50 "1"
       "国家对体育赛事活动实行分级分类管理，具体办法由国务院体育行政部门规定。"
     methods := [.literal]
     conclusion := "国家对体育赛事活动实行分级分类管理 ∧ 国务院体育行政部门规定具体办法的，第50条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第50条两要件：分级分类管理与具体办法的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国家对体育赛事活动实行分级分类管理，是否国务院体育行政部门规定具体办法。"] },
   fun f =>
     f.stateImplementsGradedClassifiedManagementOfSportsEvents.and
       f.stateCouncilSportsDepartmentPrescribesMeasures⟩

theorem art50_sports_event_graded_management_iff (f : SportsEventGradedManagementFacts) :
    art50SportsEventGradedManagement.expected f = .established ↔
      (f.stateImplementsGradedClassifiedManagementOfSportsEvents = .established ∧
        f.stateCouncilSportsDepartmentPrescribesMeasures = .established) := by
  unfold art50SportsEventGradedManagement
  simp only [FactStatus.and_eq_established_iff]

theorem art50_sports_event_graded_management_negated_iff (f : SportsEventGradedManagementFacts) :
    art50SportsEventGradedManagement.expected f = .negated ↔
      (f.stateImplementsGradedClassifiedManagementOfSportsEvents = .negated ∨
        f.stateCouncilSportsDepartmentPrescribesMeasures = .negated) := by
  unfold art50SportsEventGradedManagement
  simp only [FactStatus.and_eq_negated_iff]

theorem art50_sports_event_graded_management_edges :
    art50SportsEventGradedManagement.expected ⟨.established, .established⟩ = .established ∧
    art50SportsEventGradedManagement.expected ⟨.negated, .established⟩ = .negated ∧
    art50SportsEventGradedManagement.expected ⟨.established, .negated⟩ = .negated ∧
    art50SportsEventGradedManagement.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art50SportsEventGradedManagement.reading.source.provision.article.base,
        art50SportsEventGradedManagement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(50, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SportsEventGradedManagement
