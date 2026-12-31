import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第八十二条：公共体育场地设施规划、程序与无障碍建设

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第八十二条：

县级以上地方人民政府应当将本行政区域内公共体育场地设施的建设纳入国民经济和社会发展规划、国土空间规划，未经法定程序不得变更。

公共体育场地设施的规划设计和竣工验收，应当征求本级人民政府体育行政部门意见。

公共体育场地设施的设计和建设，应当符合国家无障碍环境建设要求，有效满足老年人、残疾人等特定群体的无障碍需求。

本模块核验第82条：将公共体育场地设施建设纳入国民经济和社会发展规划、国土空间规划 ∧ 未经法定程序不得变更 ∧ 规划设计和竣工验收征求本级政府体育行政部门意见 ∧ 设计和建设符合国家无障碍环境建设要求 ∧ 有效满足老年人、残疾人等特定群体无障碍需求 → 第82条要求成立。
各项规划、程序与无障碍要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.PublicVenuesPlanningAccessibility

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 82, "1"⟩
  quotation := "县级以上地方人民政府应当将本行政区域内公共体育场地设施的建设纳入国民经济和社会发展规划、国土空间规划，未经法定程序不得变更。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 82, "2"⟩
  quotation := "公共体育场地设施的规划设计和竣工验收，应当征求本级人民政府体育行政部门意见。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 82, "3"⟩
  quotation := "公共体育场地设施的设计和建设，应当符合国家无障碍环境建设要求，有效满足老年人、残疾人等特定群体的无障碍需求。"

@[legal_model] structure PublicVenuesPlanningAccessibilityFacts where
  /-- 将所需公共体育场地设施建设纳入国民经济和社会发展规划、国土空间规划。 -/
  includesPublicVenuesInDevelopmentAndTerritorialPlans : FactStatus
  /-- 未经法定程序不得变更规划。 -/
  noChangeWithoutLegalProcedure : FactStatus
  /-- 规划设计和竣工验收征求本级人民政府体育行政部门意见。 -/
  solicitsSportsDepartmentOpinionInDesignAndAcceptance : FactStatus
  /-- 设计和建设符合国家无障碍环境建设要求。 -/
  designAndConstructionMeetNationalAccessibilityRequirements : FactStatus
  /-- 有效满足老年人、残疾人等特定群体的无障碍需求。 -/
  effectivelyMeetsAccessibilityNeedsOfSpecificGroups : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art82PublicVenuesPlanningAccessibility :
    LegalModel (PublicVenuesPlanningAccessibilityFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定公共体育场地设施规划设计和竣工验收应征求本级体育行政部门意见。"⟩,
       ⟨paragraph3Text, .relatedProvision, "第三款规定设计和建设应符合国家无障碍环境建设要求并满足特定群体无障碍需求。"⟩]
     conclusion := "纳入发展规划和国土空间规划 ∧ 未经法定程序不得变更 ∧ 规划设计及竣工验收征求体育行政部门意见 ∧ 符合国家无障碍环境建设要求 ∧ 有效满足特定群体无障碍需求的，第82条要求成立；五要件之一不成立的不成立。"
     scopeNote := "只核第82条五要件：规划纳入、程序意见与无障碍建设要求的认定由外部事实或有权解释核定；“等”为开放式列举。"
     externalFacts := ["是否纳入国民经济和社会发展规划、国土空间规划，是否未经法定程序不得变更，是否规划设计和竣工验收征求体育行政部门意见，是否符合国家无障碍环境建设要求，是否有效满足老年人、残疾人等特定群体无障碍需求。"] },
   fun f =>
     (((f.includesPublicVenuesInDevelopmentAndTerritorialPlans.and
        f.noChangeWithoutLegalProcedure).and
        f.solicitsSportsDepartmentOpinionInDesignAndAcceptance).and
        f.designAndConstructionMeetNationalAccessibilityRequirements).and
        f.effectivelyMeetsAccessibilityNeedsOfSpecificGroups⟩

theorem art82_public_venues_planning_accessibility_iff (f : PublicVenuesPlanningAccessibilityFacts) :
    art82PublicVenuesPlanningAccessibility.expected f = .established ↔
      (f.includesPublicVenuesInDevelopmentAndTerritorialPlans = .established ∧
        f.noChangeWithoutLegalProcedure = .established ∧
        f.solicitsSportsDepartmentOpinionInDesignAndAcceptance = .established ∧
        f.designAndConstructionMeetNationalAccessibilityRequirements = .established ∧
        f.effectivelyMeetsAccessibilityNeedsOfSpecificGroups = .established) := by
  unfold art82PublicVenuesPlanningAccessibility
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art82_public_venues_planning_accessibility_negated_iff (f : PublicVenuesPlanningAccessibilityFacts) :
    art82PublicVenuesPlanningAccessibility.expected f = .negated ↔
      (f.includesPublicVenuesInDevelopmentAndTerritorialPlans = .negated ∨
        f.noChangeWithoutLegalProcedure = .negated ∨
        f.solicitsSportsDepartmentOpinionInDesignAndAcceptance = .negated ∨
        f.designAndConstructionMeetNationalAccessibilityRequirements = .negated ∨
        f.effectivelyMeetsAccessibilityNeedsOfSpecificGroups = .negated) := by
  unfold art82PublicVenuesPlanningAccessibility
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art82_public_venues_planning_accessibility_edges :
    art82PublicVenuesPlanningAccessibility.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art82PublicVenuesPlanningAccessibility.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art82PublicVenuesPlanningAccessibility.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art82PublicVenuesPlanningAccessibility.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art82PublicVenuesPlanningAccessibility.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art82PublicVenuesPlanningAccessibility.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art82PublicVenuesPlanningAccessibility.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision articles and paragraphs"]
theorem art82_supporting_provisions :
    (paragraph2Text.provision.article.base = 82 ∧ paragraph2Text.provision.paragraph = "2") ∧
    (paragraph3Text.provision.article.base = 82 ∧ paragraph3Text.provision.paragraph = "3") := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art82PublicVenuesPlanningAccessibility.reading.source.provision.article.base,
        art82PublicVenuesPlanningAccessibility.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(82, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.PublicVenuesPlanningAccessibility
