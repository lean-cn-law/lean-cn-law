import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国进出口商品检验法》第二条：国家商检部门与地方商检机构

现行《中华人民共和国进出口商品检验法》（`cn_05_008`，2021-04-29 修正并施行）第二条：

国务院设立进出口商品检验部门（以下简称国家商检部门），主管全国进出口商品检验工作。国家商检部门设在各地的进出口商品检验机构（以下简称商检机构）管理所辖地区的进出口商品检验工作。

本模块分句核验第2条：
- 第一句：国务院设立国家商检部门并主管全国进出口商品检验工作 → 第一句要求成立。
- 第二句：国家商检部门设在各地的商检机构管理所辖地区进出口商品检验工作 → 第二句要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.ImportExportInspection.AdministrationAndInstitutions

open CnLaw CnLaw.Organization

@[legal_model] structure NationalDepartmentFacts where
  /-- 国务院设立进出口商品检验部门，主管全国进出口商品检验工作。 -/
  nationalInspectionDepartmentInChargeOfNationalWork : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2NationalDepartment :
    LegalModel (NationalDepartmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 2 "1"
       "国务院设立进出口商品检验部门（以下简称国家商检部门），主管全国进出口商品检验工作。国家商检部门设在各地的进出口商品检验机构（以下简称商检机构）管理所辖地区的进出口商品检验工作。", methods := [.literal]
     conclusion := "国务院设立国家商检部门并主管全国进出口商品检验工作的，第2条第一句要求成立；否则不成立。"
     scopeNote := "只核第2条第一句：国务院设立国家商检部门及主管全国工作的认定由外部事实或有权解释核定。"
     externalFacts := ["国务院是否设立进出口商品检验部门并主管全国进出口商品检验工作。"] },
   fun f => f.nationalInspectionDepartmentInChargeOfNationalWork⟩

theorem art2_national_department_iff (f : NationalDepartmentFacts) :
    art2NationalDepartment.expected f = .established ↔
      f.nationalInspectionDepartmentInChargeOfNationalWork = .established := by
  unfold art2NationalDepartment
  rfl

theorem art2_national_department_negated_iff (f : NationalDepartmentFacts) :
    art2NationalDepartment.expected f = .negated ↔
      f.nationalInspectionDepartmentInChargeOfNationalWork = .negated := by
  unfold art2NationalDepartment
  rfl

theorem art2_national_department_edges :
    art2NationalDepartment.expected ⟨.established⟩ = .established ∧
    art2NationalDepartment.expected ⟨.negated⟩ = .negated ∧
    art2NationalDepartment.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure LocalInstitutionsFacts where
  /-- 国家商检部门设在各地的商检机构管理所辖地区的进出口商品检验工作。 -/
  localInspectionInstitutionsManageInspectionWorkInJurisdiction : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2LocalInstitutions :
    LegalModel (LocalInstitutionsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 2 "1"
       "国务院设立进出口商品检验部门（以下简称国家商检部门），主管全国进出口商品检验工作。国家商检部门设在各地的进出口商品检验机构（以下简称商检机构）管理所辖地区的进出口商品检验工作。", methods := [.literal]
     conclusion := "国家商检部门设在各地的商检机构管理所辖地区进出口商品检验工作的，第2条第二句要求成立；否则不成立。"
     scopeNote := "只核第2条第二句：各地商检机构及所辖地区管理工作的认定由外部事实或有权解释核定。"
     externalFacts := ["国家商检部门设在各地的商检机构是否管理所辖地区的进出口商品检验工作。"] },
   fun f => f.localInspectionInstitutionsManageInspectionWorkInJurisdiction⟩

theorem art2_local_institutions_iff (f : LocalInstitutionsFacts) :
    art2LocalInstitutions.expected f = .established ↔
      f.localInspectionInstitutionsManageInspectionWorkInJurisdiction = .established := by
  unfold art2LocalInstitutions
  rfl

theorem art2_local_institutions_negated_iff (f : LocalInstitutionsFacts) :
    art2LocalInstitutions.expected f = .negated ↔
      f.localInspectionInstitutionsManageInspectionWorkInJurisdiction = .negated := by
  unfold art2LocalInstitutions
  rfl

theorem art2_local_institutions_edges :
    art2LocalInstitutions.expected ⟨.established⟩ = .established ∧
    art2LocalInstitutions.expected ⟨.negated⟩ = .negated ∧
    art2LocalInstitutions.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art2NationalDepartment.reading.source.provision.article.base,
        art2NationalDepartment.reading.source.provision.paragraph),
     (art2LocalInstitutions.reading.source.provision.article.base,
        art2LocalInstitutions.reading.source.provision.paragraph)] =
      [(2, "1"), (2, "1")] := rfl

end CnLaw.Semantics.Economic.ImportExportInspection.AdministrationAndInstitutions
