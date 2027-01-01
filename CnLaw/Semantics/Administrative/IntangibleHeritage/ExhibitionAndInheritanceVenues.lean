import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国非物质文化遗产法》第三十六条：展示场所和传承场所的设立与使用

现行《中华人民共和国非物质文化遗产法》（`cn_04_056`，2011-02-25 通过，2011-06-01 施行）第三十六条：

国家鼓励和支持公民、法人和其他组织依法设立非物质文化遗产展示场所和传承场所，展示和传承非物质文化遗产代表性项目。

本模块核验第36条：国家鼓励和支持公民、法人和其他组织依法设立展示场所和传承场所 ∧ 展示和传承代表性项目 → 第36条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.IntangibleHeritage.ExhibitionAndInheritanceVenues

open CnLaw CnLaw.Organization

@[legal_model] structure ExhibitionAndInheritanceVenuesFacts where
  /-- 国家鼓励和支持公民、法人和其他组织依法设立非物质文化遗产展示场所和传承场所。 -/
  stateEncouragesEstablishingExhibitionAndInheritanceVenues : FactStatus
  /-- 展示和传承非物质文化遗产代表性项目。 -/
  venuesDisplayAndInheritRepresentativeItems : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art36ExhibitionAndInheritanceVenues :
    LegalModel (ExhibitionAndInheritanceVenuesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_056", "2011-02-25"⟩ 36 "1"
       "国家鼓励和支持公民、法人和其他组织依法设立非物质文化遗产展示场所和传承场所，展示和传承非物质文化遗产代表性项目。"
     methods := [.literal]
     conclusion := "国家鼓励和支持公民、法人和其他组织依法设立展示场所和传承场所 ∧ 展示和传承非物质文化遗产代表性项目的，第36条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第36条两要件：鼓励支持设立场所与展示传承代表性项目的认定由外部事实或有权解释核定。"
     externalFacts := ["国家是否鼓励和支持公民、法人和其他组织依法设立非物质文化遗产展示场所和传承场所，是否展示和传承非物质文化遗产代表性项目。"] },
   fun f =>
     f.stateEncouragesEstablishingExhibitionAndInheritanceVenues.and
       f.venuesDisplayAndInheritRepresentativeItems⟩

theorem art36_exhibition_and_inheritance_venues_iff (f : ExhibitionAndInheritanceVenuesFacts) :
    art36ExhibitionAndInheritanceVenues.expected f = .established ↔
      (f.stateEncouragesEstablishingExhibitionAndInheritanceVenues = .established ∧
        f.venuesDisplayAndInheritRepresentativeItems = .established) := by
  unfold art36ExhibitionAndInheritanceVenues
  simp only [FactStatus.and_eq_established_iff]

theorem art36_exhibition_and_inheritance_venues_negated_iff (f : ExhibitionAndInheritanceVenuesFacts) :
    art36ExhibitionAndInheritanceVenues.expected f = .negated ↔
      (f.stateEncouragesEstablishingExhibitionAndInheritanceVenues = .negated ∨
        f.venuesDisplayAndInheritRepresentativeItems = .negated) := by
  unfold art36ExhibitionAndInheritanceVenues
  simp only [FactStatus.and_eq_negated_iff]

theorem art36_exhibition_and_inheritance_venues_edges :
    art36ExhibitionAndInheritanceVenues.expected ⟨.established, .established⟩ = .established ∧
    art36ExhibitionAndInheritanceVenues.expected ⟨.negated, .established⟩ = .negated ∧
    art36ExhibitionAndInheritanceVenues.expected ⟨.established, .negated⟩ = .negated ∧
    art36ExhibitionAndInheritanceVenues.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art36ExhibitionAndInheritanceVenues.reading.source.provision.article.base,
        art36ExhibitionAndInheritanceVenues.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(36, "1")] := rfl

end CnLaw.Semantics.Administrative.IntangibleHeritage.ExhibitionAndInheritanceVenues
