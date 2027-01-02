import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第五十四条：反兴奋剂制度与综合治理

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第五十四条：

国家建立健全反兴奋剂制度。

县级以上人民政府体育行政部门会同卫生健康、教育、公安、工信、商务、药品监管、交通运输、海关、农业、市场监管等部门，对兴奋剂问题实施综合治理。

本模块核验第54条：国家建立健全反兴奋剂制度 ∧ 县级以上人民政府体育行政部门会同有关部门对兴奋剂问题实施综合治理 → 第54条要求成立。
制度内容与综合治理的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.AntiDopingSystemAndGovernance

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 54, "1"⟩
  quotation := "国家建立健全反兴奋剂制度。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 54, "2"⟩
  quotation := "县级以上人民政府体育行政部门会同卫生健康、教育、公安、工信、商务、药品监管、交通运输、海关、农业、市场监管等部门，对兴奋剂问题实施综合治理。"

@[legal_model] structure AntiDopingSystemAndGovernanceFacts where
  /-- 国家建立健全反兴奋剂制度。 -/
  stateEstablishesAndImprovesAntiDopingSystem : FactStatus
  /-- 县级以上人民政府体育行政部门会同有关部门对兴奋剂问题实施综合治理。 -/
  comprehensiveGovernanceBySportsDepartmentWithRelevantDepartments : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art54AntiDopingSystemAndGovernance :
    LegalModel (AntiDopingSystemAndGovernanceFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定县级以上人民政府体育行政部门会同卫生健康、教育、公安等部门对兴奋剂问题实施综合治理。"⟩]
     conclusion := "国家建立健全反兴奋剂制度 ∧ 县级以上人民政府体育行政部门会同有关部门对兴奋剂问题实施综合治理的，第54条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第54条两要件：反兴奋剂制度与综合治理的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国家建立健全反兴奋剂制度，是否县级以上人民政府体育行政部门会同有关部门对兴奋剂问题实施综合治理。"] },
   fun f =>
     f.stateEstablishesAndImprovesAntiDopingSystem.and
       f.comprehensiveGovernanceBySportsDepartmentWithRelevantDepartments⟩

theorem art54_anti_doping_governance_iff (f : AntiDopingSystemAndGovernanceFacts) :
    art54AntiDopingSystemAndGovernance.expected f = .established ↔
      (f.stateEstablishesAndImprovesAntiDopingSystem = .established ∧
        f.comprehensiveGovernanceBySportsDepartmentWithRelevantDepartments = .established) := by
  unfold art54AntiDopingSystemAndGovernance
  simp only [FactStatus.and_eq_established_iff]

theorem art54_anti_doping_governance_negated_iff (f : AntiDopingSystemAndGovernanceFacts) :
    art54AntiDopingSystemAndGovernance.expected f = .negated ↔
      (f.stateEstablishesAndImprovesAntiDopingSystem = .negated ∨
        f.comprehensiveGovernanceBySportsDepartmentWithRelevantDepartments = .negated) := by
  unfold art54AntiDopingSystemAndGovernance
  simp only [FactStatus.and_eq_negated_iff]

theorem art54_anti_doping_governance_edges :
    art54AntiDopingSystemAndGovernance.expected ⟨.established, .established⟩ = .established ∧
    art54AntiDopingSystemAndGovernance.expected ⟨.negated, .established⟩ = .negated ∧
    art54AntiDopingSystemAndGovernance.expected ⟨.established, .negated⟩ = .negated ∧
    art54AntiDopingSystemAndGovernance.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision article and paragraph"]
theorem art54_supporting_provision :
    paragraph2Text.provision.article.base = 54 ∧
      paragraph2Text.provision.paragraph = "2" := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art54AntiDopingSystemAndGovernance.reading.source.provision.article.base,
        art54AntiDopingSystemAndGovernance.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(54, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.AntiDopingSystemAndGovernance
