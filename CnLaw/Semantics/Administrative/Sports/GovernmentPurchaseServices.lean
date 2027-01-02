import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第八十条：政府购买公共体育服务

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第八十条：

国家支持通过政府购买服务的方式提供公共体育服务，提高公共体育服务水平。

本模块核验第80条：国家支持通过政府购买服务的方式提供公共体育服务 ∧ 提高公共体育服务水平 → 第80条要求成立。
购买服务与水平的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.GovernmentPurchaseServices

open CnLaw CnLaw.Organization

@[legal_model] structure GovernmentPurchaseServicesFacts where
  /-- 国家支持通过政府购买服务的方式提供公共体育服务。 -/
  supportsProvidingPublicSportsServicesThroughGovernmentPurchase : FactStatus
  /-- 提高公共体育服务水平。 -/
  improvesPublicSportsServiceLevel : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art80GovernmentPurchaseServices :
    LegalModel (GovernmentPurchaseServicesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 80 "1"
       "国家支持通过政府购买服务的方式提供公共体育服务，提高公共体育服务水平。"
     methods := [.literal]
     conclusion := "国家支持通过政府购买服务的方式提供公共体育服务 ∧ 提高公共体育服务水平的，第80条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第80条两要件：政府购买服务方式与公共体育服务水平的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国家支持通过政府购买服务的方式提供公共体育服务，是否提高公共体育服务水平。"] },
   fun f =>
     f.supportsProvidingPublicSportsServicesThroughGovernmentPurchase.and
       f.improvesPublicSportsServiceLevel⟩

theorem art80_government_purchase_services_iff (f : GovernmentPurchaseServicesFacts) :
    art80GovernmentPurchaseServices.expected f = .established ↔
      (f.supportsProvidingPublicSportsServicesThroughGovernmentPurchase = .established ∧
        f.improvesPublicSportsServiceLevel = .established) := by
  unfold art80GovernmentPurchaseServices
  simp only [FactStatus.and_eq_established_iff]

theorem art80_government_purchase_services_negated_iff (f : GovernmentPurchaseServicesFacts) :
    art80GovernmentPurchaseServices.expected f = .negated ↔
      (f.supportsProvidingPublicSportsServicesThroughGovernmentPurchase = .negated ∨
        f.improvesPublicSportsServiceLevel = .negated) := by
  unfold art80GovernmentPurchaseServices
  simp only [FactStatus.and_eq_negated_iff]

theorem art80_government_purchase_services_edges :
    art80GovernmentPurchaseServices.expected ⟨.established, .established⟩ = .established ∧
    art80GovernmentPurchaseServices.expected ⟨.negated, .established⟩ = .negated ∧
    art80GovernmentPurchaseServices.expected ⟨.established, .negated⟩ = .negated ∧
    art80GovernmentPurchaseServices.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art80GovernmentPurchaseServices.reading.source.provision.article.base,
        art80GovernmentPurchaseServices.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(80, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.GovernmentPurchaseServices
