import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第二十条：地方人民政府支持全民健身活动

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第二十条：

地方各级人民政府和有关部门应当为全民健身活动提供必要的条件，支持、保障全民健身活动的开展。

本模块核验第20条：地方各级人民政府和有关部门 ∧ 为全民健身活动提供必要的条件 ∧ 支持、保障全民健身活动的开展 → 第20条要求成立。
“必要的条件”“支持、保障”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.LocalGovernmentSupport

open CnLaw CnLaw.Organization

@[legal_model] structure LocalGovernmentSupportFacts where
  /-- 地方各级人民政府和有关部门。 -/
  isLocalPeopleGovernmentOrRelevantDepartment : FactStatus
  /-- 为全民健身活动提供必要的条件。 -/
  providesNecessaryConditionsForFitnessActivities : FactStatus
  /-- 支持、保障全民健身活动的开展。 -/
  supportsAndSafeguardsFitnessActivities : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art20LocalGovernmentSupport :
    LegalModel (LocalGovernmentSupportFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 20 "1"
       "地方各级人民政府和有关部门应当为全民健身活动提供必要的条件，支持、保障全民健身活动的开展。"
     methods := [.literal]
     conclusion := "地方各级人民政府和有关部门 ∧ 为全民健身活动提供必要的条件 ∧ 支持、保障全民健身活动的开展的，第20条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第20条三要件：“必要的条件”“支持、保障”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否地方各级人民政府和有关部门，是否为全民健身活动提供必要的条件，是否支持、保障全民健身活动的开展。"] },
   fun f =>
     (f.isLocalPeopleGovernmentOrRelevantDepartment.and
        f.providesNecessaryConditionsForFitnessActivities).and
        f.supportsAndSafeguardsFitnessActivities⟩

theorem art20_local_government_support_iff (f : LocalGovernmentSupportFacts) :
    art20LocalGovernmentSupport.expected f = .established ↔
      (f.isLocalPeopleGovernmentOrRelevantDepartment = .established ∧
        f.providesNecessaryConditionsForFitnessActivities = .established ∧
        f.supportsAndSafeguardsFitnessActivities = .established) := by
  unfold art20LocalGovernmentSupport
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art20_local_government_support_negated_iff (f : LocalGovernmentSupportFacts) :
    art20LocalGovernmentSupport.expected f = .negated ↔
      (f.isLocalPeopleGovernmentOrRelevantDepartment = .negated ∨
        f.providesNecessaryConditionsForFitnessActivities = .negated ∨
        f.supportsAndSafeguardsFitnessActivities = .negated) := by
  unfold art20LocalGovernmentSupport
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art20_local_government_support_edges :
    art20LocalGovernmentSupport.expected ⟨.established, .established, .established⟩ = .established ∧
    art20LocalGovernmentSupport.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art20LocalGovernmentSupport.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art20LocalGovernmentSupport.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art20LocalGovernmentSupport.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art20LocalGovernmentSupport.reading.source.provision.article.base,
        art20LocalGovernmentSupport.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(20, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.LocalGovernmentSupport
