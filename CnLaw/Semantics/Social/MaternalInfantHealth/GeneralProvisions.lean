import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国母婴保健法》第一条至第六条：总则

《中华人民共和国母婴保健法》（`cn_06_011`，2017-11-04 第二次修正，2017-11-05 施行）第一章总则：
- 第一条：立法目的（保障母亲和婴儿健康、提高出生人口素质、根据宪法）；
- 第二条：国家发展母婴保健事业、提供条件和物质帮助使母婴获得医疗保健服务；扶持边远贫困地区（两款）；
- 第三条：各级人民政府领导母婴保健工作；纳入国民经济和社会发展计划（两款）；
- 第四条：国务院卫生行政部门主管全国母婴保健工作并提出分级分类指导原则、实施监督管理；国务院其他有关部门在职责范围内配合（两款）；
- 第五条：国家鼓励支持母婴保健教育科研、推广先进实用技术、普及科学知识；
- 第六条：对母婴保健工作显著成绩和科研显著成果的组织个人给予奖励。

本模块不认定立法缺陷；母婴保健具体范围、机构职责、显著成绩及奖励认定由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Social.MaternalInfantHealth.GeneralProvisions

open CnLaw CnLaw.Organization

@[legal_model] structure Art1Facts where
  safeguardsMothersAndInfantsHealth : FactStatus
  improvesBirthPopulationQuality : FactStatus
  enactedAccordingToConstitution : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1 :
    LegalModel (Art1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_011", "2017-11-05"⟩ 1 "1"
       "为了保障母亲和婴儿健康，提高出生人口素质，根据宪法，制定本法。"
     methods := [.literal]
     conclusion := "保障母亲和婴儿健康 ∧ 提高出生人口素质 ∧ 根据宪法 全部成立的，第1条立法目的成立；任一项不成立的不成立。"
     scopeNote := "只核第1条立法目的：具体认定由外部事实或有权解释核定；本条规定立法目的，不直接设定具体权利义务。"
     externalFacts := ["是否保障母亲和婴儿健康", "是否提高出生人口素质", "是否根据宪法制定"] },
   fun f =>
     (f.safeguardsMothersAndInfantsHealth.and
        f.improvesBirthPopulationQuality).and
        f.enactedAccordingToConstitution⟩

theorem art1_iff (f : Art1Facts) :
    art1.expected f = .established ↔
      (f.safeguardsMothersAndInfantsHealth = .established ∧
        f.improvesBirthPopulationQuality = .established ∧
        f.enactedAccordingToConstitution = .established) := by
  unfold art1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_negated_iff (f : Art1Facts) :
    art1.expected f = .negated ↔
      (f.safeguardsMothersAndInfantsHealth = .negated ∨
        f.improvesBirthPopulationQuality = .negated ∨
        f.enactedAccordingToConstitution = .negated) := by
  unfold art1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art1_edges :
    art1.expected ⟨.established, .established, .established⟩ = .established ∧
    art1.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art1.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art1.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art1.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art2Paragraph1Facts where
  developsMaternalAndInfantHealthUndertakings : FactStatus
  providesNecessaryConditionsAndMaterialAssistance : FactStatus
  enablesMothersAndInfantsToObtainHealthCareServices : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2Paragraph1 :
    LegalModel (Art2Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_011", "2017-11-05"⟩ 2 "1"
       "国家发展母婴保健事业，提供必要条件和物质帮助，使母亲和婴儿获得医疗保健服务。"
     methods := [.literal]
     conclusion := "发展母婴保健事业 ∧ 提供必要条件和物质帮助 ∧ 使母亲和婴儿获得医疗保健服务 全部成立的，第2条第1款要求成立。"
     scopeNote := "只核第2条第1款国家发展事业与服务保障：必要条件、物质帮助及医疗保健服务认定由外部事实或有权解释核定。"
     externalFacts := ["是否发展母婴保健事业", "是否提供必要条件和物质帮助", "是否使母亲和婴儿获得医疗保健服务"] },
   fun f =>
     (f.developsMaternalAndInfantHealthUndertakings.and
        f.providesNecessaryConditionsAndMaterialAssistance).and
        f.enablesMothersAndInfantsToObtainHealthCareServices⟩

theorem art2_paragraph1_iff (f : Art2Paragraph1Facts) :
    art2Paragraph1.expected f = .established ↔
      (f.developsMaternalAndInfantHealthUndertakings = .established ∧
        f.providesNecessaryConditionsAndMaterialAssistance = .established ∧
        f.enablesMothersAndInfantsToObtainHealthCareServices = .established) := by
  unfold art2Paragraph1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art2_paragraph1_negated_iff (f : Art2Paragraph1Facts) :
    art2Paragraph1.expected f = .negated ↔
      (f.developsMaternalAndInfantHealthUndertakings = .negated ∨
        f.providesNecessaryConditionsAndMaterialAssistance = .negated ∨
        f.enablesMothersAndInfantsToObtainHealthCareServices = .negated) := by
  unfold art2Paragraph1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art2_paragraph1_edges :
    art2Paragraph1.expected ⟨.established, .established, .established⟩ = .established ∧
    art2Paragraph1.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art2Paragraph1.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art2Paragraph1.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art2Paragraph1.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art2Paragraph2Facts where
  concernsRemoteOrPovertyStrickenArea : FactStatus
  stateGivesSupportToMaternalAndInfantHealthUndertaking : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2Paragraph2 :
    LegalModel (Art2Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_011", "2017-11-05"⟩ 2 "2"
       "国家对边远贫困地区的母婴保健事业给予扶持。"
     methods := [.literal]
     conclusion := "边远贫困地区的母婴保健事业，国家给予扶持；不属于边远贫困地区视为未触发。"
     scopeNote := "只核第2条第2款边远贫困地区扶持：边远贫困地区及扶持事实由外部事实或有权解释核定。"
     externalFacts := ["是否属于边远贫困地区", "国家是否给予扶持"] },
   fun f =>
     f.concernsRemoteOrPovertyStrickenArea.not.or
       f.stateGivesSupportToMaternalAndInfantHealthUndertaking⟩

theorem art2_paragraph2_iff (f : Art2Paragraph2Facts) :
    art2Paragraph2.expected f = .established ↔
      (f.concernsRemoteOrPovertyStrickenArea = .negated ∨
        f.stateGivesSupportToMaternalAndInfantHealthUndertaking = .established) := by
  unfold art2Paragraph2
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art2_paragraph2_negated_iff (f : Art2Paragraph2Facts) :
    art2Paragraph2.expected f = .negated ↔
      (f.concernsRemoteOrPovertyStrickenArea = .established ∧
        f.stateGivesSupportToMaternalAndInfantHealthUndertaking = .negated) := by
  unfold art2Paragraph2
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art2_paragraph2_edges :
    art2Paragraph2.expected ⟨.negated, .negated⟩ = .established ∧
    art2Paragraph2.expected ⟨.established, .established⟩ = .established ∧
    art2Paragraph2.expected ⟨.established, .negated⟩ = .negated ∧
    art2Paragraph2.expected ⟨.undetermined, .established⟩ = .established ∧
    art2Paragraph2.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art3Paragraph1Facts where
  isPeopleGovernmentAtAnyLevel : FactStatus
  leadsMaternalAndInfantHealthWork : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3Paragraph1 :
    LegalModel (Art3Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_011", "2017-11-05"⟩ 3 "1"
       "各级人民政府领导母婴保健工作。"
     methods := [.literal]
     conclusion := "各级人民政府，须领导母婴保健工作；非政府视为未触发。"
     scopeNote := "只核第3条第1款各级政府领导职责：政府层级及领导方式由外部事实或有权解释核定。"
     externalFacts := ["是否为各级人民政府", "是否领导母婴保健工作"] },
   fun f =>
     f.isPeopleGovernmentAtAnyLevel.not.or f.leadsMaternalAndInfantHealthWork⟩

theorem art3_paragraph1_iff (f : Art3Paragraph1Facts) :
    art3Paragraph1.expected f = .established ↔
      (f.isPeopleGovernmentAtAnyLevel = .negated ∨
        f.leadsMaternalAndInfantHealthWork = .established) := by
  unfold art3Paragraph1
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art3_paragraph1_negated_iff (f : Art3Paragraph1Facts) :
    art3Paragraph1.expected f = .negated ↔
      (f.isPeopleGovernmentAtAnyLevel = .established ∧
        f.leadsMaternalAndInfantHealthWork = .negated) := by
  unfold art3Paragraph1
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art3_paragraph1_edges :
    art3Paragraph1.expected ⟨.negated, .negated⟩ = .established ∧
    art3Paragraph1.expected ⟨.established, .established⟩ = .established ∧
    art3Paragraph1.expected ⟨.established, .negated⟩ = .negated ∧
    art3Paragraph1.expected ⟨.undetermined, .established⟩ = .established ∧
    art3Paragraph1.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art3Paragraph2Facts where
  isMaternalAndInfantHealthUndertaking : FactStatus
  includedInNationalEconomicAndSocialDevelopmentPlan : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3Paragraph2 :
    LegalModel (Art3Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_011", "2017-11-05"⟩ 3 "2"
       "母婴保健事业应当纳入国民经济和社会发展计划。"
     methods := [.literal]
     conclusion := "母婴保健事业，须纳入国民经济和社会发展计划；不属于母婴保健事业视为未触发。"
     scopeNote := "只核第3条第2款纳入国民经济和社会发展计划：规划纳入事实由外部事实或有权解释核定。"
     externalFacts := ["是否属于母婴保健事业", "是否纳入国民经济和社会发展计划"] },
   fun f =>
     f.isMaternalAndInfantHealthUndertaking.not.or
       f.includedInNationalEconomicAndSocialDevelopmentPlan⟩

theorem art3_paragraph2_iff (f : Art3Paragraph2Facts) :
    art3Paragraph2.expected f = .established ↔
      (f.isMaternalAndInfantHealthUndertaking = .negated ∨
        f.includedInNationalEconomicAndSocialDevelopmentPlan = .established) := by
  unfold art3Paragraph2
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art3_paragraph2_negated_iff (f : Art3Paragraph2Facts) :
    art3Paragraph2.expected f = .negated ↔
      (f.isMaternalAndInfantHealthUndertaking = .established ∧
        f.includedInNationalEconomicAndSocialDevelopmentPlan = .negated) := by
  unfold art3Paragraph2
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art3_paragraph2_edges :
    art3Paragraph2.expected ⟨.negated, .negated⟩ = .established ∧
    art3Paragraph2.expected ⟨.established, .established⟩ = .established ∧
    art3Paragraph2.expected ⟨.established, .negated⟩ = .negated ∧
    art3Paragraph2.expected ⟨.undetermined, .established⟩ = .established ∧
    art3Paragraph2.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art4Paragraph1Facts where
  isStateCouncilHealthAdministrativeDepartment : FactStatus
  administersNationalMaternalAndInfantHealthWork : FactStatus
  proposesGradedAndClassifiedGuidancePrinciplesAccordingToRegionalConditions : FactStatus
  supervisesAndManagesNationalMaternalAndInfantHealthWork : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4Paragraph1 :
    LegalModel (Art4Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_011", "2017-11-05"⟩ 4 "1"
       "国务院卫生行政部门主管全国母婴保健工作，根据不同地区情况提出分级分类指导原则，并对全国母婴保健工作实施监督管理。"
     methods := [.literal]
     conclusion := "国务院卫生行政部门，须主管全国母婴保健工作 ∧ 根据不同地区情况提出分级分类指导原则 ∧ 对全国母婴保健工作实施监督管理；非该部门视为未触发。"
     scopeNote := "只核第4条第1款国务院卫生行政部门职责：主管部门身份、指导原则及监督管理事实由外部事实或有权解释核定。"
     externalFacts := ["是否为国务院卫生行政部门", "是否主管全国母婴保健工作", "是否根据不同地区情况提出分级分类指导原则", "是否对全国母婴保健工作实施监督管理"] },
   fun f =>
     f.isStateCouncilHealthAdministrativeDepartment.not.or
       ((f.administersNationalMaternalAndInfantHealthWork.and
          f.proposesGradedAndClassifiedGuidancePrinciplesAccordingToRegionalConditions).and
          f.supervisesAndManagesNationalMaternalAndInfantHealthWork)⟩

theorem art4_paragraph1_iff (f : Art4Paragraph1Facts) :
    art4Paragraph1.expected f = .established ↔
      (f.isStateCouncilHealthAdministrativeDepartment = .negated ∨
        (f.administersNationalMaternalAndInfantHealthWork = .established ∧
          f.proposesGradedAndClassifiedGuidancePrinciplesAccordingToRegionalConditions = .established ∧
          f.supervisesAndManagesNationalMaternalAndInfantHealthWork = .established)) := by
  unfold art4Paragraph1
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art4_paragraph1_negated_iff (f : Art4Paragraph1Facts) :
    art4Paragraph1.expected f = .negated ↔
      (f.isStateCouncilHealthAdministrativeDepartment = .established ∧
        (f.administersNationalMaternalAndInfantHealthWork = .negated ∨
          f.proposesGradedAndClassifiedGuidancePrinciplesAccordingToRegionalConditions = .negated ∨
          f.supervisesAndManagesNationalMaternalAndInfantHealthWork = .negated)) := by
  unfold art4Paragraph1
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art4_paragraph1_edges :
    art4Paragraph1.expected ⟨.negated, .negated, .negated, .negated⟩ = .established ∧
    art4Paragraph1.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art4Paragraph1.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art4Paragraph1.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art4Paragraph1.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art4Paragraph1.expected ⟨.undetermined, .established, .established, .established⟩ = .established ∧
    art4Paragraph1.expected ⟨.undetermined, .negated, .negated, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art4Paragraph2Facts where
  isOtherRelevantStateCouncilDepartment : FactStatus
  withinItsOwnDuties : FactStatus
  cooperatesWithHealthAdministrativeDepartmentToDoMaternalAndInfantHealthWork : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4Paragraph2 :
    LegalModel (Art4Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_011", "2017-11-05"⟩ 4 "2"
       "国务院其他有关部门在各自职责范围内，配合卫生行政部门做好母婴保健工作。"
     methods := [.literal]
     conclusion := "国务院其他有关部门，在各自职责范围内 ∧ 配合卫生行政部门做好母婴保健工作；非该部门或非职责范围视为未触发。"
     scopeNote := "只核第4条第2款国务院其他有关部门配合职责：部门身份、职责范围及配合事实由外部事实或有权解释核定。"
     externalFacts := ["是否为国务院其他有关部门", "是否在各自职责范围内", "是否配合卫生行政部门做好母婴保健工作"] },
   fun f =>
     (f.isOtherRelevantStateCouncilDepartment.and f.withinItsOwnDuties).not.or
       f.cooperatesWithHealthAdministrativeDepartmentToDoMaternalAndInfantHealthWork⟩

theorem art4_paragraph2_iff (f : Art4Paragraph2Facts) :
    art4Paragraph2.expected f = .established ↔
      (f.isOtherRelevantStateCouncilDepartment = .negated ∨ f.withinItsOwnDuties = .negated ∨
        f.cooperatesWithHealthAdministrativeDepartmentToDoMaternalAndInfantHealthWork = .established) := by
  unfold art4Paragraph2
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art4_paragraph2_negated_iff (f : Art4Paragraph2Facts) :
    art4Paragraph2.expected f = .negated ↔
      (f.isOtherRelevantStateCouncilDepartment = .established ∧ f.withinItsOwnDuties = .established ∧
        f.cooperatesWithHealthAdministrativeDepartmentToDoMaternalAndInfantHealthWork = .negated) := by
  unfold art4Paragraph2
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art4_paragraph2_edges :
    art4Paragraph2.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art4Paragraph2.expected ⟨.established, .established, .established⟩ = .established ∧
    art4Paragraph2.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art4Paragraph2.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art4Paragraph2.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art4Paragraph2.expected ⟨.undetermined, .established, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art5Facts where
  encouragesAndSupportsEducationAndResearchInMaternalAndInfantHealth : FactStatus
  promotesAdvancedAndPracticalMaternalAndInfantHealthTechnologies : FactStatus
  popularizesMaternalAndInfantHealthScientificKnowledge : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5 :
    LegalModel (Art5Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_011", "2017-11-05"⟩ 5 "1"
       "国家鼓励、支持母婴保健领域的教育和科学研究，推广先进、实用的母婴保健技术，普及母婴保健科学知识。"
     methods := [.literal]
     conclusion := "鼓励支持教育和科学研究 ∧ 推广先进实用技术 ∧ 普及科学知识 全部成立的，第5条要求成立。"
     scopeNote := "只核第5条国家鼓励支持教育科研、推广技术与普及知识：具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否鼓励、支持母婴保健领域的教育和科学研究", "是否推广先进、实用的母婴保健技术", "是否普及母婴保健科学知识"] },
   fun f =>
     (f.encouragesAndSupportsEducationAndResearchInMaternalAndInfantHealth.and
        f.promotesAdvancedAndPracticalMaternalAndInfantHealthTechnologies).and
        f.popularizesMaternalAndInfantHealthScientificKnowledge⟩

theorem art5_iff (f : Art5Facts) :
    art5.expected f = .established ↔
      (f.encouragesAndSupportsEducationAndResearchInMaternalAndInfantHealth = .established ∧
        f.promotesAdvancedAndPracticalMaternalAndInfantHealthTechnologies = .established ∧
        f.popularizesMaternalAndInfantHealthScientificKnowledge = .established) := by
  unfold art5
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art5_negated_iff (f : Art5Facts) :
    art5.expected f = .negated ↔
      (f.encouragesAndSupportsEducationAndResearchInMaternalAndInfantHealth = .negated ∨
        f.promotesAdvancedAndPracticalMaternalAndInfantHealthTechnologies = .negated ∨
        f.popularizesMaternalAndInfantHealthScientificKnowledge = .negated) := by
  unfold art5
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art5_edges :
    art5.expected ⟨.established, .established, .established⟩ = .established ∧
    art5.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art5.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art5.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art5.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art6Facts where
  hasOutstandingPerformanceInMaternalAndInfantHealthWork : FactStatus
  hasSignificantAchievementInMaternalAndInfantHealthScientificResearch : FactStatus
  rewarded : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6 :
    LegalModel (Art6Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_011", "2017-11-05"⟩ 6 "1"
       "对在母婴保健工作中做出显著成绩和在母婴保健科学研究中取得显著成果的组织和个人，应当给予奖励。"
     methods := [.literal]
     conclusion := "在母婴保健工作中有显著成绩 ∨ 在母婴保健科学研究中取得显著成果 → 给予奖励；两项情形均不成立视为未触发。"
     scopeNote := "只核第6条奖励条件：显著成绩、显著成果及奖励认定由外部事实或有权解释核定。"
     externalFacts := ["是否在母婴保健工作中做出显著成绩", "是否在母婴保健科学研究中取得显著成果", "是否给予奖励"] },
   fun f =>
     (f.hasOutstandingPerformanceInMaternalAndInfantHealthWork.or
        f.hasSignificantAchievementInMaternalAndInfantHealthScientificResearch).not.or
        f.rewarded⟩

theorem art6_iff (f : Art6Facts) :
    art6.expected f = .established ↔
      ((f.hasOutstandingPerformanceInMaternalAndInfantHealthWork = .negated ∧
          f.hasSignificantAchievementInMaternalAndInfantHealthScientificResearch = .negated) ∨
        f.rewarded = .established) := by
  unfold art6
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.or_eq_negated_iff]

theorem art6_negated_iff (f : Art6Facts) :
    art6.expected f = .negated ↔
      ((f.hasOutstandingPerformanceInMaternalAndInfantHealthWork = .established ∨
          f.hasSignificantAchievementInMaternalAndInfantHealthScientificResearch = .established) ∧
        f.rewarded = .negated) := by
  unfold art6
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.or_eq_established_iff]

theorem art6_edges :
    art6.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art6.expected ⟨.established, .negated, .established⟩ = .established ∧
    art6.expected ⟨.negated, .established, .established⟩ = .established ∧
    art6.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art6.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art6.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art1.reading.source.provision.article.base, art1.reading.source.provision.paragraph),
     (art2Paragraph1.reading.source.provision.article.base, art2Paragraph1.reading.source.provision.paragraph),
     (art2Paragraph2.reading.source.provision.article.base, art2Paragraph2.reading.source.provision.paragraph),
     (art3Paragraph1.reading.source.provision.article.base, art3Paragraph1.reading.source.provision.paragraph),
     (art3Paragraph2.reading.source.provision.article.base, art3Paragraph2.reading.source.provision.paragraph),
     (art4Paragraph1.reading.source.provision.article.base, art4Paragraph1.reading.source.provision.paragraph),
     (art4Paragraph2.reading.source.provision.article.base, art4Paragraph2.reading.source.provision.paragraph),
     (art5.reading.source.provision.article.base, art5.reading.source.provision.paragraph),
     (art6.reading.source.provision.article.base, art6.reading.source.provision.paragraph)] =
      [(1, "1"), (2, "1"), (2, "2"), (3, "1"), (3, "2"), (4, "1"), (4, "2"), (5, "1"), (6, "1")] := rfl

end CnLaw.Semantics.Social.MaternalInfantHealth.GeneralProvisions
