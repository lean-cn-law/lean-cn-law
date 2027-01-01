import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专利法》第三条：专利行政管理职责

现行《中华人民共和国专利法》（`cn_03_003`，2020-10-17 修正，2021-06-01 施行）第三条分两款：

第一款：国务院专利行政部门负责管理全国的专利工作；统一受理和审查专利申请，依法授予专利权。

第二款：省、自治区、直辖市人民政府管理专利工作的部门负责本行政区域内的专利管理工作。

本模块按两款分别建模：第1款国务院专利行政部门三项职责合取；第2款省级部门职责及本行政区域范围两项合取。
本模块不认定立法缺陷；部门职责行使、受理审查与授权行为，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAdministration

open CnLaw CnLaw.Organization

@[legal_model] structure StateCouncilDepartmentFacts where
  /-- 国务院专利行政部门负责管理全国的专利工作。 -/
  stateCouncilPatentAdministrationDepartmentResponsibleForNationalPatentWorkManagement : FactStatus
  /-- 统一受理和审查专利申请。 -/
  uniformlyAcceptsAndExaminesPatentApplications : FactStatus
  /-- 依法授予专利权。 -/
  grantsPatentRightsAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3StateCouncilDepartment :
    LegalModel (StateCouncilDepartmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 3 "1"
       "国务院专利行政部门负责管理全国的专利工作；统一受理和审查专利申请，依法授予专利权。"
     methods := [.literal]
     conclusion := "管理全国专利工作 ∧ 统一受理和审查专利申请 ∧ 依法授予专利权 三项全部成立 → 第3条第1款职责要求成立。"
     scopeNote := "只核第3条第1款国务院专利行政部门三项职责：专利工作管理、统一受理审查和依法授权的具体认定由外部事实或有权解释核定；国务院专利行政部门为责任主体，不另作主体类型门控。"
     externalFacts := ["是否负责管理全国的专利工作", "是否统一受理和审查专利申请", "是否依法授予专利权"] },
   fun f =>
     (f.stateCouncilPatentAdministrationDepartmentResponsibleForNationalPatentWorkManagement.and
        f.uniformlyAcceptsAndExaminesPatentApplications).and
        f.grantsPatentRightsAccordingToLaw⟩

theorem art3_state_council_department_iff (f : StateCouncilDepartmentFacts) :
    art3StateCouncilDepartment.expected f = .established ↔
      (f.stateCouncilPatentAdministrationDepartmentResponsibleForNationalPatentWorkManagement = .established ∧
        f.uniformlyAcceptsAndExaminesPatentApplications = .established ∧
        f.grantsPatentRightsAccordingToLaw = .established) := by
  unfold art3StateCouncilDepartment
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art3_state_council_department_negated_iff (f : StateCouncilDepartmentFacts) :
    art3StateCouncilDepartment.expected f = .negated ↔
      (f.stateCouncilPatentAdministrationDepartmentResponsibleForNationalPatentWorkManagement = .negated ∨
        f.uniformlyAcceptsAndExaminesPatentApplications = .negated ∨
        f.grantsPatentRightsAccordingToLaw = .negated) := by
  unfold art3StateCouncilDepartment
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art3_state_council_department_edges :
    art3StateCouncilDepartment.expected ⟨.established, .established, .established⟩ = .established ∧
    art3StateCouncilDepartment.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art3StateCouncilDepartment.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art3StateCouncilDepartment.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art3StateCouncilDepartment.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure LocalDepartmentFacts where
  /-- 省、自治区、直辖市人民政府管理专利工作的部门负责专利管理工作。 -/
  provincialPatentManagementDepartmentsResponsibleForPatentManagementWork : FactStatus
  /-- 管理职责限于本行政区域内。 -/
  responsibilityIsWithinTheirAdministrativeRegion : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3LocalDepartments :
    LegalModel (LocalDepartmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 3 "2"
       "省、自治区、直辖市人民政府管理专利工作的部门负责本行政区域内的专利管理工作。"
     methods := [.literal]
     conclusion := "省级专利管理部门负责专利管理工作 ∧ 职责限于本行政区域内 两项均成立 → 第3条第2款要求成立。"
     scopeNote := "只核第3条第2款省级专利管理部门职责：负责主体及其本行政区域范围的具体认定由外部事实或有权解释核定；部门类型不另作主体门控。"
     externalFacts := ["省级人民政府管理专利工作的部门是否负责专利管理工作", "该职责是否限于本行政区域内"] },
   fun f =>
     f.provincialPatentManagementDepartmentsResponsibleForPatentManagementWork.and
       f.responsibilityIsWithinTheirAdministrativeRegion⟩

theorem art3_local_departments_iff (f : LocalDepartmentFacts) :
    art3LocalDepartments.expected f = .established ↔
      (f.provincialPatentManagementDepartmentsResponsibleForPatentManagementWork = .established ∧
        f.responsibilityIsWithinTheirAdministrativeRegion = .established) := by
  unfold art3LocalDepartments
  simp only [FactStatus.and_eq_established_iff]

theorem art3_local_departments_negated_iff (f : LocalDepartmentFacts) :
    art3LocalDepartments.expected f = .negated ↔
      (f.provincialPatentManagementDepartmentsResponsibleForPatentManagementWork = .negated ∨
        f.responsibilityIsWithinTheirAdministrativeRegion = .negated) := by
  unfold art3LocalDepartments
  simp only [FactStatus.and_eq_negated_iff]

theorem art3_local_departments_edges :
    art3LocalDepartments.expected ⟨.established, .established⟩ = .established ∧
    art3LocalDepartments.expected ⟨.negated, .established⟩ = .negated ∧
    art3LocalDepartments.expected ⟨.established, .negated⟩ = .negated ∧
    art3LocalDepartments.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art3StateCouncilDepartment.reading.source.provision.article.base,
        art3StateCouncilDepartment.reading.source.provision.paragraph),
     (art3LocalDepartments.reading.source.provision.article.base,
        art3LocalDepartments.reading.source.provision.paragraph)] =
      [(3, "1"), (3, "2")] := rfl

end CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAdministration
