import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第四十条：购买社会工作服务、项目委托与跨地区帮扶交流

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第四十条：

社区矫正机构可以通过公开择优购买社区矫正社会工作服务或者其他社会服务，为社区矫正对象在教育、心理辅导、职业技能培训、社会关系改善等方面提供必要的帮扶。

社区矫正机构也可以通过项目委托社会组织等方式开展上述帮扶活动。国家鼓励有经验和资源的社会组织跨地区开展帮扶交流和示范活动。

本模块核验第40条的三组要件：
购买服务：通过公开择优购买社区矫正社会工作服务或者其他社会服务 ∧ 为社区矫正对象在教育、心理辅导、职业技能培训、社会关系改善等方面提供必要的帮扶 → 第40条第一款要求成立；
项目委托：通过项目委托社会组织等方式 ∧ 开展帮扶活动 → 第40条第二款第一句要求成立；
跨地区交流：国家鼓励有经验和资源的社会组织 ∧ 跨地区开展帮扶交流和示范活动 → 第40条第二款第二句要求成立。
“公开择优购买”“社区矫正社会工作服务或者其他社会服务”“教育、心理辅导、职业技能培训、社会关系改善等方面”“项目委托社会组织等方式”“有经验和资源的社会组织”“跨地区”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.PurchasedServices

open CnLaw CnLaw.Organization

/-! ## 一、第40条第一款：公开择优购买服务 -/

@[legal_model] structure PurchasingServicesFacts where
  /-- 通过公开择优购买社区矫正社会工作服务或者其他社会服务。 -/
  purchasesThroughOpenCompetitiveProcurement : FactStatus
  /-- 为社区矫正对象在教育、心理辅导、职业技能培训、社会关系改善等方面提供必要的帮扶。 -/
  providesAssistanceInSpecifiedAreas : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art40PurchasingServices :
    LegalModel (PurchasingServicesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 40 "1"
       "社区矫正机构可以通过公开择优购买社区矫正社会工作服务或者其他社会服务，为社区矫正对象在教育、心理辅导、职业技能培训、社会关系改善等方面提供必要的帮扶。"
     methods := [.literal]
     conclusion := "通过公开择优购买社区矫正社会工作服务或者其他社会服务 ∧ 为社区矫正对象在教育、心理辅导、职业技能培训、社会关系改善等方面提供必要的帮扶的，第40条第一款要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第40条第一款购买服务的二要件：“公开择优购买”“社区矫正社会工作服务或者其他社会服务”“教育、心理辅导、职业技能培训、社会关系改善等方面”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否通过公开择优购买社区矫正社会工作服务或者其他社会服务，是否在教育、心理辅导、职业技能培训、社会关系改善等方面提供必要的帮扶。"] },
   fun f =>
     f.purchasesThroughOpenCompetitiveProcurement.and
       f.providesAssistanceInSpecifiedAreas⟩

theorem art40_purchasing_services_iff (f : PurchasingServicesFacts) :
    art40PurchasingServices.expected f = .established ↔
      (f.purchasesThroughOpenCompetitiveProcurement = .established ∧
        f.providesAssistanceInSpecifiedAreas = .established) := by
  unfold art40PurchasingServices
  simp only [FactStatus.and_eq_established_iff]

theorem art40_purchasing_services_negated_iff (f : PurchasingServicesFacts) :
    art40PurchasingServices.expected f = .negated ↔
      (f.purchasesThroughOpenCompetitiveProcurement = .negated ∨
        f.providesAssistanceInSpecifiedAreas = .negated) := by
  unfold art40PurchasingServices
  simp only [FactStatus.and_eq_negated_iff]

theorem art40_purchasing_services_edges :
    art40PurchasingServices.expected ⟨.established, .established⟩ = .established ∧
    art40PurchasingServices.expected ⟨.negated, .established⟩ = .negated ∧
    art40PurchasingServices.expected ⟨.established, .negated⟩ = .negated ∧
    art40PurchasingServices.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第40条第二款第一句：项目委托等方式 -/

@[legal_model] structure ProjectEntrustmentFacts where
  /-- 通过项目委托社会组织等方式。 -/
  entrustsSocialOrganizationsThroughProjectsEtc : FactStatus
  /-- 开展上述帮扶活动。 -/
  carriesOutAssistanceActivities : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art40ProjectEntrustment :
    LegalModel (ProjectEntrustmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 40 "2"
       "社区矫正机构也可以通过项目委托社会组织等方式开展上述帮扶活动。"
     methods := [.literal]
     conclusion := "通过项目委托社会组织等方式 ∧ 开展上述帮扶活动的，第40条第二款第一句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第40条第二款第一句项目委托的二要件：“项目委托社会组织等方式”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否通过项目委托社会组织等方式，是否开展上述帮扶活动。"] },
   fun f =>
     f.entrustsSocialOrganizationsThroughProjectsEtc.and
       f.carriesOutAssistanceActivities⟩

theorem art40_project_entrustment_iff (f : ProjectEntrustmentFacts) :
    art40ProjectEntrustment.expected f = .established ↔
      (f.entrustsSocialOrganizationsThroughProjectsEtc = .established ∧
        f.carriesOutAssistanceActivities = .established) := by
  unfold art40ProjectEntrustment
  simp only [FactStatus.and_eq_established_iff]

theorem art40_project_entrustment_negated_iff (f : ProjectEntrustmentFacts) :
    art40ProjectEntrustment.expected f = .negated ↔
      (f.entrustsSocialOrganizationsThroughProjectsEtc = .negated ∨
        f.carriesOutAssistanceActivities = .negated) := by
  unfold art40ProjectEntrustment
  simp only [FactStatus.and_eq_negated_iff]

theorem art40_project_entrustment_edges :
    art40ProjectEntrustment.expected ⟨.established, .established⟩ = .established ∧
    art40ProjectEntrustment.expected ⟨.negated, .established⟩ = .negated ∧
    art40ProjectEntrustment.expected ⟨.established, .negated⟩ = .negated ∧
    art40ProjectEntrustment.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 三、第40条第二款第二句：跨地区开展帮扶交流和示范活动 -/

@[legal_model] structure CrossRegionalExchangeFacts where
  /-- 国家鼓励有经验和资源的社会组织。 -/
  stateEncouragesExperiencedAndResourcedSocialOrganizations : FactStatus
  /-- 跨地区开展帮扶交流和示范活动。 -/
  conductsCrossRegionalExchangeAndDemonstration : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art40CrossRegionalExchange :
    LegalModel (CrossRegionalExchangeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 40 "2"
       "国家鼓励有经验和资源的社会组织跨地区开展帮扶交流和示范活动。"
     methods := [.literal]
     conclusion := "国家鼓励有经验和资源的社会组织 ∧ 跨地区开展帮扶交流和示范活动的，第40条第二款第二句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第40条第二款第二句跨地区交流的二要件：“有经验和资源的社会组织”“跨地区”的认定由外部事实或有权解释核定。"
     externalFacts := ["国家是否鼓励有经验和资源的社会组织，是否跨地区开展帮扶交流和示范活动。"] },
   fun f =>
     f.stateEncouragesExperiencedAndResourcedSocialOrganizations.and
       f.conductsCrossRegionalExchangeAndDemonstration⟩

theorem art40_cross_regional_exchange_iff (f : CrossRegionalExchangeFacts) :
    art40CrossRegionalExchange.expected f = .established ↔
      (f.stateEncouragesExperiencedAndResourcedSocialOrganizations = .established ∧
        f.conductsCrossRegionalExchangeAndDemonstration = .established) := by
  unfold art40CrossRegionalExchange
  simp only [FactStatus.and_eq_established_iff]

theorem art40_cross_regional_exchange_negated_iff (f : CrossRegionalExchangeFacts) :
    art40CrossRegionalExchange.expected f = .negated ↔
      (f.stateEncouragesExperiencedAndResourcedSocialOrganizations = .negated ∨
        f.conductsCrossRegionalExchangeAndDemonstration = .negated) := by
  unfold art40CrossRegionalExchange
  simp only [FactStatus.and_eq_negated_iff]

theorem art40_cross_regional_exchange_edges :
    art40CrossRegionalExchange.expected ⟨.established, .established⟩ = .established ∧
    art40CrossRegionalExchange.expected ⟨.negated, .established⟩ = .negated ∧
    art40CrossRegionalExchange.expected ⟨.established, .negated⟩ = .negated ∧
    art40CrossRegionalExchange.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art40PurchasingServices.reading.source.provision.article.base,
        art40PurchasingServices.reading.source.provision.paragraph),
      (art40ProjectEntrustment.reading.source.provision.article.base,
        art40ProjectEntrustment.reading.source.provision.paragraph),
      (art40CrossRegionalExchange.reading.source.provision.article.base,
        art40CrossRegionalExchange.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(40, "1"), (40, "2"), (40, "2")] := rfl

end CnLaw.Semantics.CommunityCorrections.PurchasedServices
