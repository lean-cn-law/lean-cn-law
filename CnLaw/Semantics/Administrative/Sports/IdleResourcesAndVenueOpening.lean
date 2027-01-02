import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第八十六条：闲置资源建设体育场地设施与单位设施开放

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第八十六条：

国家鼓励充分、合理利用旧厂房、仓库、老旧商业设施等闲置资源建设用于公民日常健身的体育场地设施，鼓励和支持机关、学校、企业事业单位的体育场地设施向公众开放。

本模块核验第86条：国家鼓励充分、合理利用旧厂房、仓库、老旧商业设施等闲置资源建设用于公民日常健身的体育场地设施 ∧ 鼓励和支持机关、学校、企业事业单位的体育场地设施向公众开放 → 第86条要求成立。
两项鼓励支持举措的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.IdleResourcesAndVenueOpening

open CnLaw CnLaw.Organization

@[legal_model] structure IdleResourcesAndVenueOpeningFacts where
  /-- 鼓励充分、合理利用旧厂房、仓库、老旧商业设施等闲置资源建设健身体育场地设施。 -/
  encouragesUseOfIdleResourcesForFitnessVenues : FactStatus
  /-- 鼓励和支持机关、学校、企业事业单位的体育场地设施向公众开放。 -/
  encouragesInstitutionalVenuesOpeningToPublic : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art86IdleResourcesAndVenueOpening :
    LegalModel (IdleResourcesAndVenueOpeningFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 86 "1"
       "国家鼓励充分、合理利用旧厂房、仓库、老旧商业设施等闲置资源建设用于公民日常健身的体育场地设施，鼓励和支持机关、学校、企业事业单位的体育场地设施向公众开放。"
     methods := [.literal]
     conclusion := "鼓励充分合理利用旧厂房、仓库、老旧商业设施等闲置资源建设健身体育场地设施 ∧ 鼓励和支持机关、学校、企业事业单位体育场地设施向公众开放的，第86条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第86条两要件：闲置资源范围与单位场地开放的认定由外部事实或有权解释核定；“等”为开放式列举。"
     externalFacts := ["是否鼓励充分、合理利用旧厂房、仓库、老旧商业设施等闲置资源建设健身体育场地设施，是否鼓励和支持机关、学校、企业事业单位的体育场地设施向公众开放。"] },
   fun f =>
     f.encouragesUseOfIdleResourcesForFitnessVenues.and
       f.encouragesInstitutionalVenuesOpeningToPublic⟩

theorem art86_idle_resources_venue_opening_iff (f : IdleResourcesAndVenueOpeningFacts) :
    art86IdleResourcesAndVenueOpening.expected f = .established ↔
      (f.encouragesUseOfIdleResourcesForFitnessVenues = .established ∧
        f.encouragesInstitutionalVenuesOpeningToPublic = .established) := by
  unfold art86IdleResourcesAndVenueOpening
  simp only [FactStatus.and_eq_established_iff]

theorem art86_idle_resources_venue_opening_negated_iff (f : IdleResourcesAndVenueOpeningFacts) :
    art86IdleResourcesAndVenueOpening.expected f = .negated ↔
      (f.encouragesUseOfIdleResourcesForFitnessVenues = .negated ∨
        f.encouragesInstitutionalVenuesOpeningToPublic = .negated) := by
  unfold art86IdleResourcesAndVenueOpening
  simp only [FactStatus.and_eq_negated_iff]

theorem art86_idle_resources_venue_opening_edges :
    art86IdleResourcesAndVenueOpening.expected ⟨.established, .established⟩ = .established ∧
    art86IdleResourcesAndVenueOpening.expected ⟨.negated, .established⟩ = .negated ∧
    art86IdleResourcesAndVenueOpening.expected ⟨.established, .negated⟩ = .negated ∧
    art86IdleResourcesAndVenueOpening.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art86IdleResourcesAndVenueOpening.reading.source.provision.article.base,
        art86IdleResourcesAndVenueOpening.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(86, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.IdleResourcesAndVenueOpening
