import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第六条：基本公共体育服务体系

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第六条：

国家扩大公益性和基础性公共体育服务供给，推动基本公共体育服务均等化，逐步健全全民覆盖、普惠共享、城乡一体的基本公共体育服务体系。

本模块核验第6条：扩大公益性和基础性公共体育服务供给 ∧ 推动基本公共体育服务均等化 ∧ 逐步健全全民覆盖、普惠共享、城乡一体的基本公共体育服务体系 → 第6条要求成立。
各项公共体育服务举措与体系要素的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.PublicSportsServices

open CnLaw CnLaw.Organization

@[legal_model] structure PublicSportsServicesFacts where
  /-- 国家扩大公益性和基础性公共体育服务供给。 -/
  expandsPublicSportsServiceSupply : FactStatus
  /-- 推动基本公共体育服务均等化。 -/
  promotesEqualizationOfBasicPublicSportsServices : FactStatus
  /-- 逐步健全全民覆盖、普惠共享、城乡一体的基本公共体育服务体系。 -/
  improvesBasicPublicSportsServiceSystem : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6PublicSportsServices :
    LegalModel (PublicSportsServicesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 6 "1"
       "国家扩大公益性和基础性公共体育服务供给，推动基本公共体育服务均等化，逐步健全全民覆盖、普惠共享、城乡一体的基本公共体育服务体系。"
     methods := [.literal]
     conclusion := "扩大公益性和基础性公共体育服务供给 ∧ 推动基本公共体育服务均等化 ∧ 逐步健全全民覆盖、普惠共享、城乡一体的基本公共体育服务体系的，第6条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第6条三项举措：各项举措与体系要素的认定由外部事实或有权解释核定。"
     externalFacts := ["是否扩大公益性和基础性公共体育服务供给，是否推动基本公共体育服务均等化，是否逐步健全全民覆盖、普惠共享、城乡一体的基本公共体育服务体系。"] },
   fun f =>
     (f.expandsPublicSportsServiceSupply.and
        f.promotesEqualizationOfBasicPublicSportsServices).and
        f.improvesBasicPublicSportsServiceSystem⟩

theorem art6_public_sports_services_iff (f : PublicSportsServicesFacts) :
    art6PublicSportsServices.expected f = .established ↔
      (f.expandsPublicSportsServiceSupply = .established ∧
        f.promotesEqualizationOfBasicPublicSportsServices = .established ∧
        f.improvesBasicPublicSportsServiceSystem = .established) := by
  unfold art6PublicSportsServices
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art6_public_sports_services_negated_iff (f : PublicSportsServicesFacts) :
    art6PublicSportsServices.expected f = .negated ↔
      (f.expandsPublicSportsServiceSupply = .negated ∨
        f.promotesEqualizationOfBasicPublicSportsServices = .negated ∨
        f.improvesBasicPublicSportsServiceSystem = .negated) := by
  unfold art6PublicSportsServices
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art6_public_sports_services_edges :
    art6PublicSportsServices.expected ⟨.established, .established, .established⟩ = .established ∧
    art6PublicSportsServices.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art6PublicSportsServices.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art6PublicSportsServices.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art6PublicSportsServices.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art6PublicSportsServices.reading.source.provision.article.base,
        art6PublicSportsServices.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(6, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.PublicSportsServices
