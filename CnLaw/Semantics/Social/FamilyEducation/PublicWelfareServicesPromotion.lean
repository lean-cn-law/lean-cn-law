import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国家庭教育促进法》第十条：公益性家庭教育服务活动

现行《中华人民共和国家庭教育促进法》（`cn_06_028`，2021-10-23 通过，2022-01-01 施行）第十条：

国家鼓励和支持企业事业单位、社会组织及个人依法开展公益性家庭教育服务活动。

本模块核验第10条：企业事业单位、社会组织及个人依法开展公益性家庭教育服务活动 ∧ 国家鼓励和支持 → 第10条要求成立。
主体范围、公益性活动与鼓励支持的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Social.FamilyEducation.PublicWelfareServicesPromotion

open CnLaw CnLaw.Organization

@[legal_model] structure PublicWelfareServicesFacts where
  /-- 企业事业单位、社会组织及个人依法开展公益性家庭教育服务活动。 -/
  eligibleEntitiesCarryOutPublicWelfareFamilyEducationServicesPerLaw : FactStatus
  /-- 国家鼓励和支持。 -/
  stateEncouragesAndSupports : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art10PublicWelfareServices :
    LegalModel (PublicWelfareServicesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_028", "2022-01-01"⟩ 10 "1"
       "国家鼓励和支持企业事业单位、社会组织及个人依法开展公益性家庭教育服务活动。"
     methods := [.literal]
     conclusion := "企业事业单位、社会组织及个人依法开展公益性家庭教育服务活动 ∧ 国家鼓励和支持的，第10条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第10条两要件：主体范围、公益性活动与国家鼓励支持的认定由外部事实或有权解释核定。"
     externalFacts := ["是否企业事业单位、社会组织及个人依法开展公益性家庭教育服务活动，是否国家鼓励和支持。"] },
   fun f =>
     f.eligibleEntitiesCarryOutPublicWelfareFamilyEducationServicesPerLaw.and
       f.stateEncouragesAndSupports⟩

theorem art10_public_welfare_services_iff (f : PublicWelfareServicesFacts) :
    art10PublicWelfareServices.expected f = .established ↔
      (f.eligibleEntitiesCarryOutPublicWelfareFamilyEducationServicesPerLaw = .established ∧
        f.stateEncouragesAndSupports = .established) := by
  unfold art10PublicWelfareServices
  simp only [FactStatus.and_eq_established_iff]

theorem art10_public_welfare_services_negated_iff (f : PublicWelfareServicesFacts) :
    art10PublicWelfareServices.expected f = .negated ↔
      (f.eligibleEntitiesCarryOutPublicWelfareFamilyEducationServicesPerLaw = .negated ∨
        f.stateEncouragesAndSupports = .negated) := by
  unfold art10PublicWelfareServices
  simp only [FactStatus.and_eq_negated_iff]

theorem art10_public_welfare_services_edges :
    art10PublicWelfareServices.expected ⟨.established, .established⟩ = .established ∧
    art10PublicWelfareServices.expected ⟨.negated, .established⟩ = .negated ∧
    art10PublicWelfareServices.expected ⟨.established, .negated⟩ = .negated ∧
    art10PublicWelfareServices.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art10PublicWelfareServices.reading.source.provision.article.base,
        art10PublicWelfareServices.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(10, "1")] := rfl

end CnLaw.Semantics.Social.FamilyEducation.PublicWelfareServicesPromotion
