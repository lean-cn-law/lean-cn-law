import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第一百零一条：体育监督检查职责

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第一百零一条：

县级以上人民政府体育行政部门和有关部门应当积极履行监督检查职责，发现违反本法规定行为的，应当及时做出处理。对不属于本部门主管事项的，应当及时书面通知并移交相关部门查处。

本模块核验第101条：县级以上人民政府体育行政部门和有关部门积极履行监督检查职责 ∧ 发现违反本法规定行为及时做出处理 ∧ 对不属于本部门主管事项及时书面通知并移交相关部门查处 → 第101条要求成立。
监督检查、处理与移交的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SupervisionInspectionDuties

open CnLaw CnLaw.Organization

@[legal_model] structure SupervisionInspectionDutiesFacts where
  /-- 县级以上人民政府体育行政部门和有关部门积极履行监督检查职责。 -/
  activelyPerformSupervisionInspectionDuties : FactStatus
  /-- 发现违反本法规定行为的及时做出处理。 -/
  timelyHandleDiscoveredViolations : FactStatus
  /-- 对不属于本部门主管事项的及时书面通知并移交相关部门查处。 -/
  notifyInWritingAndTransferNonJurisdictionMatters : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art101SupervisionInspectionDuties :
    LegalModel (SupervisionInspectionDutiesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 101 "1"
       "县级以上人民政府体育行政部门和有关部门应当积极履行监督检查职责，发现违反本法规定行为的，应当及时做出处理。对不属于本部门主管事项的，应当及时书面通知并移交相关部门查处。"
     methods := [.literal]
     conclusion := "积极履行监督检查职责 ∧ 发现违法行为及时做出处理 ∧ 对不属于本部门主管事项及时书面通知并移交的，第101条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第101条三要件：监督检查、处理与移交的认定由外部事实或有权解释核定。"
     externalFacts := ["是否县级以上人民政府体育行政部门和有关部门积极履行监督检查职责，是否发现违法行为及时做出处理，是否对不属于本部门主管事项及时书面通知并移交相关部门查处。"] },
   fun f =>
     (f.activelyPerformSupervisionInspectionDuties.and
        f.timelyHandleDiscoveredViolations).and
        f.notifyInWritingAndTransferNonJurisdictionMatters⟩

theorem art101_supervision_inspection_duties_iff (f : SupervisionInspectionDutiesFacts) :
    art101SupervisionInspectionDuties.expected f = .established ↔
      (f.activelyPerformSupervisionInspectionDuties = .established ∧
        f.timelyHandleDiscoveredViolations = .established ∧
        f.notifyInWritingAndTransferNonJurisdictionMatters = .established) := by
  unfold art101SupervisionInspectionDuties
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art101_supervision_inspection_duties_negated_iff (f : SupervisionInspectionDutiesFacts) :
    art101SupervisionInspectionDuties.expected f = .negated ↔
      (f.activelyPerformSupervisionInspectionDuties = .negated ∨
        f.timelyHandleDiscoveredViolations = .negated ∨
        f.notifyInWritingAndTransferNonJurisdictionMatters = .negated) := by
  unfold art101SupervisionInspectionDuties
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art101_supervision_inspection_duties_edges :
    art101SupervisionInspectionDuties.expected ⟨.established, .established, .established⟩ = .established ∧
    art101SupervisionInspectionDuties.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art101SupervisionInspectionDuties.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art101SupervisionInspectionDuties.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art101SupervisionInspectionDuties.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art101SupervisionInspectionDuties.reading.source.provision.article.base,
        art101SupervisionInspectionDuties.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(101, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SupervisionInspectionDuties
