import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第三十二条：学校体育场地设施配置与保护

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第三十二条：

学校应当按照国家有关标准配置体育场地、设施和器材，并定期进行检查、维护，适时予以更新。

学校体育场地必须保障体育活动需要，不得随意占用或者挪作他用。

本模块核验第32条：学校按照国家标准配置体育场地、设施和器材 ∧ 定期检查、维护并适时更新 ∧ 学校体育场地保障体育活动需要 ∧ 不得随意占用或者挪作他用 → 第32条要求成立。
各项要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SchoolSportsFacilitiesStandard

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 32, "1"⟩
  quotation := "学校应当按照国家有关标准配置体育场地、设施和器材，并定期进行检查、维护，适时予以更新。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 32, "2"⟩
  quotation := "学校体育场地必须保障体育活动需要，不得随意占用或者挪作他用。"

@[legal_model] structure SchoolSportsFacilitiesStandardFacts where
  /-- 学校按照国家有关标准配置体育场地、设施和器材。 -/
  schoolsConfigureVenuesFacilitiesPerNationalStandards : FactStatus
  /-- 定期对体育场地、设施和器材进行检查、维护，适时予以更新。 -/
  schoolsRegularlyInspectMaintainAndUpdate : FactStatus
  /-- 学校体育场地必须保障体育活动需要。 -/
  schoolVenuesMustMeetSportsActivityNeeds : FactStatus
  /-- 不得随意占用或者挪作他用。 -/
  noArbitraryOccupationOrDivertedUse : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art32SchoolSportsFacilitiesStandard :
    LegalModel (SchoolSportsFacilitiesStandardFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定学校体育场地必须保障体育活动需要，不得随意占用或者挪作他用。"⟩]
     conclusion := "学校按国家标准配置场地设施器材 ∧ 定期检查维护更新 ∧ 场地保障体育活动需要 ∧ 不得随意占用或挪作他用的，第32条要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第32条四要件：国家标准、检查维护更新、场地保障与禁止占用的认定由外部事实或有权解释核定。"
     externalFacts := ["是否按国家有关标准配置体育场地、设施和器材，是否定期检查、维护并适时更新，是否保障体育活动需要，是否随意占用或挪作他用。"] },
   fun f =>
     ((f.schoolsConfigureVenuesFacilitiesPerNationalStandards.and
        f.schoolsRegularlyInspectMaintainAndUpdate).and
        f.schoolVenuesMustMeetSportsActivityNeeds).and
        f.noArbitraryOccupationOrDivertedUse⟩

theorem art32_school_facilities_standard_iff (f : SchoolSportsFacilitiesStandardFacts) :
    art32SchoolSportsFacilitiesStandard.expected f = .established ↔
      (f.schoolsConfigureVenuesFacilitiesPerNationalStandards = .established ∧
        f.schoolsRegularlyInspectMaintainAndUpdate = .established ∧
        f.schoolVenuesMustMeetSportsActivityNeeds = .established ∧
        f.noArbitraryOccupationOrDivertedUse = .established) := by
  unfold art32SchoolSportsFacilitiesStandard
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art32_school_facilities_standard_negated_iff (f : SchoolSportsFacilitiesStandardFacts) :
    art32SchoolSportsFacilitiesStandard.expected f = .negated ↔
      (f.schoolsConfigureVenuesFacilitiesPerNationalStandards = .negated ∨
        f.schoolsRegularlyInspectMaintainAndUpdate = .negated ∨
        f.schoolVenuesMustMeetSportsActivityNeeds = .negated ∨
        f.noArbitraryOccupationOrDivertedUse = .negated) := by
  unfold art32SchoolSportsFacilitiesStandard
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art32_school_facilities_standard_edges :
    art32SchoolSportsFacilitiesStandard.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art32SchoolSportsFacilitiesStandard.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art32SchoolSportsFacilitiesStandard.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art32SchoolSportsFacilitiesStandard.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art32SchoolSportsFacilitiesStandard.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art32SchoolSportsFacilitiesStandard.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision article and paragraph"]
theorem art32_supporting_provision :
    paragraph2Text.provision.article.base = 32 ∧
      paragraph2Text.provision.paragraph = "2" := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art32SchoolSportsFacilitiesStandard.reading.source.provision.article.base,
        art32SchoolSportsFacilitiesStandard.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(32, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SchoolSportsFacilitiesStandard
