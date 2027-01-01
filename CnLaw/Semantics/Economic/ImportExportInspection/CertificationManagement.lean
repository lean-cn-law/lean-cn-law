import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国进出口商品检验法》第二十三条：认证认可监督管理部门实施认证管理

现行《中华人民共和国进出口商品检验法》（`cn_05_008`，2021-04-29 修正并施行）第二十三条：

国务院认证认可监督管理部门根据国家统一的认证制度，对有关的进出口商品实施认证管理。

本模块核验第23条：国务院认证认可监督管理部门根据国家统一的认证制度对有关进出口商品实施认证管理 → 第23条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.ImportExportInspection.CertificationManagement

open CnLaw CnLaw.Organization

@[legal_model] structure CertificationManagementFacts where
  /-- 国务院认证认可监督管理部门根据国家统一的认证制度，对有关的进出口商品实施认证管理。 -/
  certificationSupervisionDepartmentImplementsCertificationManagementPerUnifiedSystem : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art23CertificationManagement :
    LegalModel (CertificationManagementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 23 "1"
       "国务院认证认可监督管理部门根据国家统一的认证制度，对有关的进出口商品实施认证管理。"
     methods := [.literal]
     conclusion := "国务院认证认可监督管理部门根据国家统一认证制度对有关进出口商品实施认证管理的，第23条要求成立；否则不成立。"
     scopeNote := "只核第23条：国务院认证认可监督管理部门、国家统一认证制度及有关进出口商品认证管理的认定由外部事实或有权解释核定。"
     externalFacts := ["国务院认证认可监督管理部门是否根据国家统一的认证制度对有关的进出口商品实施认证管理。"] },
   fun f => f.certificationSupervisionDepartmentImplementsCertificationManagementPerUnifiedSystem⟩

theorem art23_certification_management_iff (f : CertificationManagementFacts) :
    art23CertificationManagement.expected f = .established ↔
      f.certificationSupervisionDepartmentImplementsCertificationManagementPerUnifiedSystem = .established := by
  unfold art23CertificationManagement
  rfl

theorem art23_certification_management_negated_iff (f : CertificationManagementFacts) :
    art23CertificationManagement.expected f = .negated ↔
      f.certificationSupervisionDepartmentImplementsCertificationManagementPerUnifiedSystem = .negated := by
  unfold art23CertificationManagement
  rfl

theorem art23_certification_management_edges :
    art23CertificationManagement.expected ⟨.established⟩ = .established ∧
    art23CertificationManagement.expected ⟨.negated⟩ = .negated ∧
    art23CertificationManagement.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art23CertificationManagement.reading.source.provision.article.base,
        art23CertificationManagement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(23, "1")] := rfl

end CnLaw.Semantics.Economic.ImportExportInspection.CertificationManagement
