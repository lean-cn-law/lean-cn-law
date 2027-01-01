import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专利法》第四十八条：专利公共服务与实施运用

现行《中华人民共和国专利法》（`cn_03_003`，2020-10-17 修正，2021-06-01 施行）第四十八条：

国务院专利行政部门、地方人民政府管理专利工作的部门应当会同同级相关部门采取措施，加强专利公共服务，促进专利实施和运用。

本模块核验第48条三项要求：会同同级相关部门采取措施、加强专利公共服务、促进专利实施和运用。
本模块不认定立法缺陷；措施、服务及实施运用促进的认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentPublicServicePromotion

open CnLaw CnLaw.Organization

@[legal_model] structure Art48Facts where
  /-- 会同同级相关部门采取措施。 -/
  takesMeasuresJointlyWithRelevantDepartmentsAtSameLevel : FactStatus
  /-- 加强专利公共服务。 -/
  strengthensPatentPublicService : FactStatus
  /-- 促进专利实施和运用。 -/
  promotesPatentImplementationAndApplication : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art48 :
    LegalModel (Art48Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 48 "1"
       "国务院专利行政部门、地方人民政府管理专利工作的部门应当会同同级相关部门采取措施，加强专利公共服务，促进专利实施和运用。"
     methods := [.literal]
     conclusion := "第48条三项要求全部成立的，第48条要求成立；任一项不成立的不成立。"
     scopeNote := "只核第48条三项要求：会同同级相关部门采取措施、加强专利公共服务及促进专利实施和运用的认定由外部事实或有权解释核定；国务院专利行政部门和地方人民政府管理专利工作的部门为责任主体，不另作主体类型门控。"
     externalFacts := ["是否会同同级相关部门采取措施", "是否加强专利公共服务", "是否促进专利实施和运用"] },
   fun f =>
     (f.takesMeasuresJointlyWithRelevantDepartmentsAtSameLevel.and
        f.strengthensPatentPublicService).and
        f.promotesPatentImplementationAndApplication⟩

theorem art48_iff (f : Art48Facts) :
    art48.expected f = .established ↔
      (f.takesMeasuresJointlyWithRelevantDepartmentsAtSameLevel = .established ∧
        f.strengthensPatentPublicService = .established ∧
        f.promotesPatentImplementationAndApplication = .established) := by
  unfold art48
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art48_negated_iff (f : Art48Facts) :
    art48.expected f = .negated ↔
      (f.takesMeasuresJointlyWithRelevantDepartmentsAtSameLevel = .negated ∨
        f.strengthensPatentPublicService = .negated ∨
        f.promotesPatentImplementationAndApplication = .negated) := by
  unfold art48
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art48_edges :
    art48.expected ⟨.established, .established, .established⟩ = .established ∧
    art48.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art48.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art48.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art48.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art48.reading.source.provision.article.base,
      art48.reading.source.provision.paragraph) = (48, "1") := rfl

end CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentPublicServicePromotion
