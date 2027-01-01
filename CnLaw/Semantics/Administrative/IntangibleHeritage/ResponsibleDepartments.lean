import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国非物质文化遗产法》第七条：文化主管部门与有关部门职责

现行《中华人民共和国非物质文化遗产法》（`cn_04_056`，2011-02-25 通过，2011-06-01 施行）第七条：

国务院文化主管部门负责全国非物质文化遗产的保护、保存工作；县级以上地方人民政府文化主管部门负责本行政区域内非物质文化遗产的保护、保存工作。

县级以上人民政府其他有关部门在各自职责范围内，负责有关非物质文化遗产的保护、保存工作。

本模块分款核验第7条：
- 第1款：国务院文化主管部门负责全国保护保存工作 ∧ 县级以上地方人民政府文化主管部门负责本行政区域内保护保存工作 → 第1款要求成立。
- 第2款：县级以上人民政府其他有关部门 ∧ 在各自职责范围内负责有关保护保存工作 → 第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.IntangibleHeritage.ResponsibleDepartments

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_056", "2011-02-25", 7, "1"⟩
  quotation := "国务院文化主管部门负责全国非物质文化遗产的保护、保存工作；县级以上地方人民政府文化主管部门负责本行政区域内非物质文化遗产的保护、保存工作。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_056", "2011-02-25", 7, "2"⟩
  quotation := "县级以上人民政府其他有关部门在各自职责范围内，负责有关非物质文化遗产的保护、保存工作。"

@[legal_model] structure CultureDepartmentResponsibilitiesFacts where
  /-- 国务院文化主管部门负责全国非物质文化遗产保护、保存工作。 -/
  stateCouncilCultureDepartmentResponsibleNationally : FactStatus
  /-- 县级以上地方人民政府文化主管部门负责本行政区域内保护、保存工作。 -/
  localCultureDepartmentResponsibleInJurisdiction : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7CultureDepartmentResponsibilities :
    LegalModel (CultureDepartmentResponsibilitiesFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "国务院文化主管部门负责全国保护保存工作 ∧ 县级以上地方人民政府文化主管部门负责本行政区域内保护保存工作的，第7条第1款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第7条第1款两要件：国务院文化主管部门与地方文化主管部门职责的认定由外部事实或有权解释核定。"
     externalFacts := ["国务院文化主管部门是否负责全国非物质文化遗产保护、保存工作，县级以上地方人民政府文化主管部门是否负责本行政区域内保护、保存工作。"] },
   fun f =>
     f.stateCouncilCultureDepartmentResponsibleNationally.and
       f.localCultureDepartmentResponsibleInJurisdiction⟩

theorem art7_culture_department_responsibilities_iff
    (f : CultureDepartmentResponsibilitiesFacts) :
    art7CultureDepartmentResponsibilities.expected f = .established ↔
      (f.stateCouncilCultureDepartmentResponsibleNationally = .established ∧
        f.localCultureDepartmentResponsibleInJurisdiction = .established) := by
  unfold art7CultureDepartmentResponsibilities
  simp only [FactStatus.and_eq_established_iff]

theorem art7_culture_department_responsibilities_negated_iff
    (f : CultureDepartmentResponsibilitiesFacts) :
    art7CultureDepartmentResponsibilities.expected f = .negated ↔
      (f.stateCouncilCultureDepartmentResponsibleNationally = .negated ∨
        f.localCultureDepartmentResponsibleInJurisdiction = .negated) := by
  unfold art7CultureDepartmentResponsibilities
  simp only [FactStatus.and_eq_negated_iff]

theorem art7_culture_department_responsibilities_edges :
    art7CultureDepartmentResponsibilities.expected ⟨.established, .established⟩ = .established ∧
    art7CultureDepartmentResponsibilities.expected ⟨.negated, .established⟩ = .negated ∧
    art7CultureDepartmentResponsibilities.expected ⟨.established, .negated⟩ = .negated ∧
    art7CultureDepartmentResponsibilities.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure OtherDepartmentResponsibilitiesFacts where
  /-- 县级以上人民政府其他有关部门。 -/
  otherRelevantDepartments : FactStatus
  /-- 在各自职责范围内负责有关保护、保存工作。 -/
  responsibleWithinOwnScope : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7OtherDepartmentResponsibilities :
    LegalModel (OtherDepartmentResponsibilitiesFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "县级以上人民政府其他有关部门 ∧ 在各自职责范围内负责有关保护保存工作的，第7条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第7条第2款两要件：其他有关部门及其职责范围的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为县级以上人民政府其他有关部门，是否在各自职责范围内负责有关非物质文化遗产保护、保存工作。"] },
   fun f =>
     f.otherRelevantDepartments.and f.responsibleWithinOwnScope⟩

theorem art7_other_department_responsibilities_iff
    (f : OtherDepartmentResponsibilitiesFacts) :
    art7OtherDepartmentResponsibilities.expected f = .established ↔
      (f.otherRelevantDepartments = .established ∧
        f.responsibleWithinOwnScope = .established) := by
  unfold art7OtherDepartmentResponsibilities
  simp only [FactStatus.and_eq_established_iff]

theorem art7_other_department_responsibilities_negated_iff
    (f : OtherDepartmentResponsibilitiesFacts) :
    art7OtherDepartmentResponsibilities.expected f = .negated ↔
      (f.otherRelevantDepartments = .negated ∨
        f.responsibleWithinOwnScope = .negated) := by
  unfold art7OtherDepartmentResponsibilities
  simp only [FactStatus.and_eq_negated_iff]

theorem art7_other_department_responsibilities_edges :
    art7OtherDepartmentResponsibilities.expected ⟨.established, .established⟩ = .established ∧
    art7OtherDepartmentResponsibilities.expected ⟨.negated, .established⟩ = .negated ∧
    art7OtherDepartmentResponsibilities.expected ⟨.established, .negated⟩ = .negated ∧
    art7OtherDepartmentResponsibilities.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art7CultureDepartmentResponsibilities.reading.source.provision.article.base,
        art7CultureDepartmentResponsibilities.reading.source.provision.paragraph),
     (art7OtherDepartmentResponsibilities.reading.source.provision.article.base,
        art7OtherDepartmentResponsibilities.reading.source.provision.paragraph)] =
      [(7, "1"), (7, "2")] := rfl

end CnLaw.Semantics.Administrative.IntangibleHeritage.ResponsibleDepartments
