import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第八十三条：居住社区配套体育场地设施

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第八十三条：

新建、改建、扩建居住社区，应当按照国家有关规定，同步规划、设计、建设用于居民日常健身的配套体育场地设施。

本模块核验第83条：新建、改建、扩建居住社区按照国家有关规定 ∧ 同步规划、设计、建设用于居民日常健身的配套体育场地设施 → 第83条要求成立。
各项要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.ResidentialCommunityFacilities

open CnLaw CnLaw.Organization

@[legal_model] structure ResidentialCommunityFacilitiesFacts where
  /-- 新建、改建、扩建居住社区。 -/
  isNewRenovatedOrExpandedResidentialCommunity : FactStatus
  /-- 按照国家有关规定。 -/
  inAccordanceWithStateProvisions : FactStatus
  /-- 同步规划、设计、建设用于居民日常健身的配套体育场地设施。 -/
  synchronouslyPlansDesignsAndConstructsSupportingFitnessVenues : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art83ResidentialCommunityFacilities :
    LegalModel (ResidentialCommunityFacilitiesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 83 "1"
       "新建、改建、扩建居住社区，应当按照国家有关规定，同步规划、设计、建设用于居民日常健身的配套体育场地设施。"
     methods := [.literal]
     conclusion := "新建、改建、扩建居住社区 ∧ 按照国家有关规定 ∧ 同步规划、设计、建设用于居民日常健身的配套体育场地设施的，第83条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第83条三要件：居住社区类型、国家规定及同步规划建设要求的认定由外部事实或有权解释核定。"
     externalFacts := ["是否新建、改建、扩建居住社区，是否按照国家有关规定，是否同步规划、设计、建设用于居民日常健身的配套体育场地设施。"] },
   fun f =>
     (f.isNewRenovatedOrExpandedResidentialCommunity.and
        f.inAccordanceWithStateProvisions).and
        f.synchronouslyPlansDesignsAndConstructsSupportingFitnessVenues⟩

theorem art83_residential_community_facilities_iff (f : ResidentialCommunityFacilitiesFacts) :
    art83ResidentialCommunityFacilities.expected f = .established ↔
      (f.isNewRenovatedOrExpandedResidentialCommunity = .established ∧
        f.inAccordanceWithStateProvisions = .established ∧
        f.synchronouslyPlansDesignsAndConstructsSupportingFitnessVenues = .established) := by
  unfold art83ResidentialCommunityFacilities
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art83_residential_community_facilities_negated_iff (f : ResidentialCommunityFacilitiesFacts) :
    art83ResidentialCommunityFacilities.expected f = .negated ↔
      (f.isNewRenovatedOrExpandedResidentialCommunity = .negated ∨
        f.inAccordanceWithStateProvisions = .negated ∨
        f.synchronouslyPlansDesignsAndConstructsSupportingFitnessVenues = .negated) := by
  unfold art83ResidentialCommunityFacilities
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art83_residential_community_facilities_edges :
    art83ResidentialCommunityFacilities.expected ⟨.established, .established, .established⟩ = .established ∧
    art83ResidentialCommunityFacilities.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art83ResidentialCommunityFacilities.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art83ResidentialCommunityFacilities.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art83ResidentialCommunityFacilities.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art83ResidentialCommunityFacilities.reading.source.provision.article.base,
        art83ResidentialCommunityFacilities.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(83, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.ResidentialCommunityFacilities
