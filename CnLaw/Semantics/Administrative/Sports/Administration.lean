import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第四条：体育行政管理体制

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第四条：

国务院体育行政部门主管全国体育工作。国务院其他有关部门在各自的职责范围内管理相关体育工作。

县级以上地方人民政府体育行政部门主管本行政区域内的体育工作。县级以上地方人民政府其他有关部门在各自的职责范围内管理相关体育工作。

本模块核验第4条四项职责：国务院体育行政部门主管全国体育工作 ∧ 国务院其他有关部门在各自职责范围内管理相关体育工作 ∧ 县级以上地方人民政府体育行政部门主管本行政区域内体育工作 ∧ 县级以上地方人民政府其他有关部门在各自职责范围内管理相关体育工作 → 第4条要求成立。
各部门职责范围与主管、管理关系的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.Administration

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 4, "1"⟩
  quotation := "国务院体育行政部门主管全国体育工作。国务院其他有关部门在各自的职责范围内管理相关体育工作。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 4, "2"⟩
  quotation := "县级以上地方人民政府体育行政部门主管本行政区域内的体育工作。县级以上地方人民政府其他有关部门在各自的职责范围内管理相关体育工作。"

@[legal_model] structure AdministrationFacts where
  /-- 国务院体育行政部门主管全国体育工作。 -/
  stateCouncilSportsDeptLeadsNationalSportsWork : FactStatus
  /-- 国务院其他有关部门在各自的职责范围内管理相关体育工作。 -/
  otherStateCouncilDeptsManageWithinDuties : FactStatus
  /-- 县级以上地方人民政府体育行政部门主管本行政区域内的体育工作。 -/
  localSportsDeptLeadsRegionalSportsWork : FactStatus
  /-- 县级以上地方人民政府其他有关部门在各自的职责范围内管理相关体育工作。 -/
  otherLocalDeptsManageWithinDuties : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4Administration :
    LegalModel (AdministrationFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定地方人民政府体育行政部门与其他有关部门的相应职责。"⟩]
     conclusion := "国务院体育行政部门主管全国体育工作 ∧ 国务院其他有关部门在各自职责范围内管理相关体育工作 ∧ 县级以上地方人民政府体育行政部门主管本行政区域内体育工作 ∧ 县级以上地方人民政府其他有关部门在各自职责范围内管理相关体育工作的，第4条要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第4条四项职责：各部门职责范围及主管、管理关系的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国务院体育行政部门主管全国体育工作，是否国务院其他有关部门在各自职责范围内管理相关体育工作，是否县级以上地方人民政府体育行政部门主管本行政区域内体育工作，是否县级以上地方人民政府其他有关部门在各自职责范围内管理相关体育工作。"] },
   fun f =>
     ((f.stateCouncilSportsDeptLeadsNationalSportsWork.and
        f.otherStateCouncilDeptsManageWithinDuties).and
        f.localSportsDeptLeadsRegionalSportsWork).and
        f.otherLocalDeptsManageWithinDuties⟩

theorem art4_administration_iff (f : AdministrationFacts) :
    art4Administration.expected f = .established ↔
      (f.stateCouncilSportsDeptLeadsNationalSportsWork = .established ∧
        f.otherStateCouncilDeptsManageWithinDuties = .established ∧
        f.localSportsDeptLeadsRegionalSportsWork = .established ∧
        f.otherLocalDeptsManageWithinDuties = .established) := by
  unfold art4Administration
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art4_administration_negated_iff (f : AdministrationFacts) :
    art4Administration.expected f = .negated ↔
      (f.stateCouncilSportsDeptLeadsNationalSportsWork = .negated ∨
        f.otherStateCouncilDeptsManageWithinDuties = .negated ∨
        f.localSportsDeptLeadsRegionalSportsWork = .negated ∨
        f.otherLocalDeptsManageWithinDuties = .negated) := by
  unfold art4Administration
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art4_administration_edges :
    art4Administration.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art4Administration.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art4Administration.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art4Administration.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art4Administration.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art4Administration.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision article and paragraph"]
theorem art4_supporting_provision :
    paragraph2Text.provision.article.base = 4 ∧
      paragraph2Text.provision.paragraph = "2" := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art4Administration.reading.source.provision.article.base,
        art4Administration.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(4, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.Administration
