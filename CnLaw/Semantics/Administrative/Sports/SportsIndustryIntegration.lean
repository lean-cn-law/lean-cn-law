import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第七十条：体育产业支持和规范发展与融合发展

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第七十条：

国家支持和规范发展体育用品制造、体育服务等体育产业，促进体育与健康、文化、旅游、养老、科技等融合发展。

本模块核验第70条：国家支持和规范发展体育用品制造、体育服务等体育产业 ∧ 促进体育与健康、文化、旅游、养老、科技等融合发展 → 第70条要求成立。
产业发展与融合发展的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SportsIndustryIntegration

open CnLaw CnLaw.Organization

@[legal_model] structure SportsIndustryIntegrationFacts where
  /-- 国家支持和规范发展体育用品制造、体育服务等体育产业。 -/
  supportsAndRegulatesSportsGoodsManufacturingAndServices : FactStatus
  /-- 促进体育与健康、文化、旅游、养老、科技等融合发展。 -/
  promotesIntegratedDevelopmentOfSportsWithRelatedSectors : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art70SportsIndustryIntegration :
    LegalModel (SportsIndustryIntegrationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 70 "1"
       "国家支持和规范发展体育用品制造、体育服务等体育产业，促进体育与健康、文化、旅游、养老、科技等融合发展。"
     methods := [.literal]
     conclusion := "国家支持和规范发展体育用品制造、体育服务等体育产业 ∧ 促进体育与健康、文化、旅游、养老、科技等融合发展的，第70条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第70条两要件：体育用品制造与体育服务产业、融合发展领域的认定由外部事实或有权解释核定；“等”为开放式列举。"
     externalFacts := ["是否国家支持和规范发展体育用品制造、体育服务等体育产业，是否促进体育与健康、文化、旅游、养老、科技等融合发展。"] },
   fun f =>
     f.supportsAndRegulatesSportsGoodsManufacturingAndServices.and
       f.promotesIntegratedDevelopmentOfSportsWithRelatedSectors⟩

theorem art70_sports_industry_integration_iff (f : SportsIndustryIntegrationFacts) :
    art70SportsIndustryIntegration.expected f = .established ↔
      (f.supportsAndRegulatesSportsGoodsManufacturingAndServices = .established ∧
        f.promotesIntegratedDevelopmentOfSportsWithRelatedSectors = .established) := by
  unfold art70SportsIndustryIntegration
  simp only [FactStatus.and_eq_established_iff]

theorem art70_sports_industry_integration_negated_iff (f : SportsIndustryIntegrationFacts) :
    art70SportsIndustryIntegration.expected f = .negated ↔
      (f.supportsAndRegulatesSportsGoodsManufacturingAndServices = .negated ∨
        f.promotesIntegratedDevelopmentOfSportsWithRelatedSectors = .negated) := by
  unfold art70SportsIndustryIntegration
  simp only [FactStatus.and_eq_negated_iff]

theorem art70_sports_industry_integration_edges :
    art70SportsIndustryIntegration.expected ⟨.established, .established⟩ = .established ∧
    art70SportsIndustryIntegration.expected ⟨.negated, .established⟩ = .negated ∧
    art70SportsIndustryIntegration.expected ⟨.established, .negated⟩ = .negated ∧
    art70SportsIndustryIntegration.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art70SportsIndustryIntegration.reading.source.provision.article.base,
        art70SportsIndustryIntegration.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(70, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SportsIndustryIntegration
