import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第八十八条：全民健身公共场地设施维护管理机制

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第八十八条：

县级以上地方人民政府应当建立全民健身公共场地设施的维护管理机制，明确管理和维护责任。

本模块核验第88条：县级以上地方人民政府建立全民健身公共场地设施维护管理机制 ∧ 明确管理和维护责任 → 第88条要求成立。
机制与责任的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.FitnessVenueMaintenance

open CnLaw CnLaw.Organization

@[legal_model] structure FitnessVenueMaintenanceFacts where
  /-- 县级以上地方人民政府建立全民健身公共场地设施的维护管理机制。 -/
  establishesMaintenanceManagementMechanism : FactStatus
  /-- 明确管理和维护责任。 -/
  clarifiesManagementAndMaintenanceResponsibilities : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art88FitnessVenueMaintenance :
    LegalModel (FitnessVenueMaintenanceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 88 "1"
       "县级以上地方人民政府应当建立全民健身公共场地设施的维护管理机制，明确管理和维护责任。"
     methods := [.literal]
     conclusion := "县级以上地方人民政府建立维护管理机制 ∧ 明确管理和维护责任的，第88条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第88条两要件：维护管理机制与责任划分的认定由外部事实或有权解释核定。"
     externalFacts := ["是否县级以上地方人民政府建立全民健身公共场地设施的维护管理机制，是否明确管理和维护责任。"] },
   fun f =>
     f.establishesMaintenanceManagementMechanism.and
       f.clarifiesManagementAndMaintenanceResponsibilities⟩

theorem art88_fitness_venue_maintenance_iff (f : FitnessVenueMaintenanceFacts) :
    art88FitnessVenueMaintenance.expected f = .established ↔
      (f.establishesMaintenanceManagementMechanism = .established ∧
        f.clarifiesManagementAndMaintenanceResponsibilities = .established) := by
  unfold art88FitnessVenueMaintenance
  simp only [FactStatus.and_eq_established_iff]

theorem art88_fitness_venue_maintenance_negated_iff (f : FitnessVenueMaintenanceFacts) :
    art88FitnessVenueMaintenance.expected f = .negated ↔
      (f.establishesMaintenanceManagementMechanism = .negated ∨
        f.clarifiesManagementAndMaintenanceResponsibilities = .negated) := by
  unfold art88FitnessVenueMaintenance
  simp only [FactStatus.and_eq_negated_iff]

theorem art88_fitness_venue_maintenance_edges :
    art88FitnessVenueMaintenance.expected ⟨.established, .established⟩ = .established ∧
    art88FitnessVenueMaintenance.expected ⟨.negated, .established⟩ = .negated ∧
    art88FitnessVenueMaintenance.expected ⟨.established, .negated⟩ = .negated ∧
    art88FitnessVenueMaintenance.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art88FitnessVenueMaintenance.reading.source.provision.article.base,
        art88FitnessVenueMaintenance.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(88, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.FitnessVenueMaintenance
