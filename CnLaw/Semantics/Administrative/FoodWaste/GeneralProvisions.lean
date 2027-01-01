import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反食品浪费法》第一条至第六条：总则与职责

现行《中华人民共和国反食品浪费法》（`cn_04_074`，2021-04-29 通过并施行）第一条至第六条：

第一条：为了防止食品浪费，保障国家粮食安全，弘扬中华民族传统美德，践行社会主义核心价值观，节约资源，保护环境，促进经济社会可持续发展，根据宪法，制定本法。

第二条：本法所称食品，是指《中华人民共和国食品安全法》规定的食品，包括各种供人食用或者饮用的食物。本法所称食品浪费，是指对可安全食用或者饮用的食品未能按照其功能目的合理利用，包括废弃、因不合理利用导致食品数量减少或者质量下降等。

第三条：国家厉行节约，反对浪费。国家坚持多措并举、精准施策、科学管理、社会共治的原则，采取技术上可行、经济上合理的措施防止和减少食品浪费。国家倡导文明、健康、节约资源、保护环境的消费方式，提倡简约适度、绿色低碳的生活方式。

第四条：各级人民政府应当加强对反食品浪费工作的领导，确定反食品浪费目标任务，建立健全反食品浪费工作机制，组织对食品浪费情况进行监测、调查、分析和评估，加强监督管理，推进反食品浪费工作。县级以上地方人民政府应当每年向社会公布反食品浪费情况，提出加强反食品浪费措施，持续推动全社会反食品浪费。

第五条：国务院发展改革、商务、市场监督管理、粮食和物资储备等部门及有关部门依照本法规定开展反食品浪费工作的职责（分五款）。

第六条：机关、人民团体、国有企业事业单位公务活动用餐规范及节俭用餐义务。

本模块按条分款建模：第1条八项立法目的与根据；第2条两款定义；第3条三款原则倡导；第4条两款项政府职责；第5条五款部门职责；第6条两款项公务用餐规范与节俭义务。
本模块不认定立法缺陷；各项职责、措施及定义认定的具体情况，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.FoodWaste.GeneralProvisions

open CnLaw CnLaw.Organization

@[legal_model] structure Art1Facts where
  preventsFoodWaste : FactStatus
  safeguardsNationalFoodSecurity : FactStatus
  promotesChineseTraditionalVirtue : FactStatus
  practicesCoreSocialistValues : FactStatus
  savesResources : FactStatus
  protectsEnvironment : FactStatus
  promotesSustainableEconomicAndSocialDevelopment : FactStatus
  enactedAccordingToConstitution : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1 :
    LegalModel (Art1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 1 "1"
       "为了防止食品浪费，保障国家粮食安全，弘扬中华民族传统美德，践行社会主义核心价值观，节约资源，保护环境，促进经济社会可持续发展，根据宪法，制定本法。"
     methods := [.literal]
     conclusion := "第1条八项立法目的与根据宪法的要求全部成立的，第1条要求成立；任一项不成立的不成立。"
     scopeNote := "只核第1条立法目的条款：各项目的实现及根据宪法制定本法的认定由外部事实或有权解释核定；本条规定立法目的，不直接设定具体权利义务。"
     externalFacts := ["是否防止食品浪费", "是否保障国家粮食安全", "是否弘扬中华民族传统美德", "是否践行社会主义核心价值观", "是否节约资源", "是否保护环境", "是否促进经济社会可持续发展", "是否根据宪法制定本法"] },
   fun f =>
     ((f.preventsFoodWaste.and f.safeguardsNationalFoodSecurity).and
        (f.promotesChineseTraditionalVirtue.and f.practicesCoreSocialistValues)).and
        (((f.savesResources.and f.protectsEnvironment).and
          f.promotesSustainableEconomicAndSocialDevelopment).and
          f.enactedAccordingToConstitution)⟩

theorem art1_iff (f : Art1Facts) :
    art1.expected f = .established ↔
      (f.preventsFoodWaste = .established ∧ f.safeguardsNationalFoodSecurity = .established ∧
        f.promotesChineseTraditionalVirtue = .established ∧ f.practicesCoreSocialistValues = .established ∧
        f.savesResources = .established ∧ f.protectsEnvironment = .established ∧
        f.promotesSustainableEconomicAndSocialDevelopment = .established ∧
        f.enactedAccordingToConstitution = .established) := by
  unfold art1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_negated_iff (f : Art1Facts) :
    art1.expected f = .negated ↔
      (f.preventsFoodWaste = .negated ∨ f.safeguardsNationalFoodSecurity = .negated ∨
        f.promotesChineseTraditionalVirtue = .negated ∨ f.practicesCoreSocialistValues = .negated ∨
        f.savesResources = .negated ∨ f.protectsEnvironment = .negated ∨
        f.promotesSustainableEconomicAndSocialDevelopment = .negated ∨
        f.enactedAccordingToConstitution = .negated) := by
  unfold art1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art1_edges :
    art1.expected ⟨.established, .established, .established, .established, .established, .established, .established, .established⟩ = .established ∧
    art1.expected ⟨.negated, .established, .established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art1.expected ⟨.established, .negated, .established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art1.expected ⟨.established, .established, .negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art1.expected ⟨.established, .established, .established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art1.expected ⟨.established, .established, .established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art1.expected ⟨.established, .established, .established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art1.expected ⟨.established, .established, .established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art1.expected ⟨.established, .established, .established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art1.expected ⟨.undetermined, .established, .established, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art2FoodFacts where
  foodMeansFoodSpecifiedInFoodSafetyLaw : FactStatus
  includesVariousFoodsForHumanConsumptionOrDrinking : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2Food :
    LegalModel (Art2FoodFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 2 "1"
       "本法所称食品，是指《中华人民共和国食品安全法》规定的食品，包括各种供人食用或者饮用的食物。"
     methods := [.literal]
     conclusion := "食品是指《食品安全法》规定的食品 ∧ 包括供人食用或者饮用的食物 两项均成立 → 第2条第1款定义要求成立。"
     scopeNote := "只核第2条第1款食品定义：食品安全法规定食品的范围及供人食用或饮用食物的认定由外部事实或有权解释核定。"
     externalFacts := ["是否指《中华人民共和国食品安全法》规定的食品", "是否包括各种供人食用或者饮用的食物"] },
   fun f =>
     f.foodMeansFoodSpecifiedInFoodSafetyLaw.and
       f.includesVariousFoodsForHumanConsumptionOrDrinking⟩

theorem art2_food_iff (f : Art2FoodFacts) :
    art2Food.expected f = .established ↔
      (f.foodMeansFoodSpecifiedInFoodSafetyLaw = .established ∧
        f.includesVariousFoodsForHumanConsumptionOrDrinking = .established) := by
  unfold art2Food
  simp only [FactStatus.and_eq_established_iff]

theorem art2_food_negated_iff (f : Art2FoodFacts) :
    art2Food.expected f = .negated ↔
      (f.foodMeansFoodSpecifiedInFoodSafetyLaw = .negated ∨
        f.includesVariousFoodsForHumanConsumptionOrDrinking = .negated) := by
  unfold art2Food
  simp only [FactStatus.and_eq_negated_iff]

theorem art2_food_edges :
    art2Food.expected ⟨.established, .established⟩ = .established ∧
    art2Food.expected ⟨.negated, .established⟩ = .negated ∧
    art2Food.expected ⟨.established, .negated⟩ = .negated ∧
    art2Food.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art2WasteFacts where
  foodWasteMeansFailureToRationallyUtilizeSafelyEdibleOrDrinkableFoodAccordingToFunctionalPurpose : FactStatus
  includesDiscardingAndQuantityReductionOrQualityDeclineDueToIrrationalUse : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2Waste :
    LegalModel (Art2WasteFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 2 "2"
       "本法所称食品浪费，是指对可安全食用或者饮用的食品未能按照其功能目的合理利用，包括废弃、因不合理利用导致食品数量减少或者质量下降等。"
     methods := [.literal]
     conclusion := "对可安全食用或饮用食品未按功能目的合理利用 ∧ 包括废弃及数量减少或质量下降等 → 第2条第2款定义要求成立。"
     scopeNote := "只核第2条第2款食品浪费定义：可安全食用或饮用、功能目的合理利用、废弃及数量减少或质量下降的认定由外部事实或有权解释核定；“等”为不穷尽列举。"
     externalFacts := ["是否对可安全食用或者饮用的食品未能按照功能目的合理利用", "是否包括废弃、因不合理利用导致食品数量减少或者质量下降等"] },
   fun f =>
     f.foodWasteMeansFailureToRationallyUtilizeSafelyEdibleOrDrinkableFoodAccordingToFunctionalPurpose.and
       f.includesDiscardingAndQuantityReductionOrQualityDeclineDueToIrrationalUse⟩

theorem art2_waste_iff (f : Art2WasteFacts) :
    art2Waste.expected f = .established ↔
      (f.foodWasteMeansFailureToRationallyUtilizeSafelyEdibleOrDrinkableFoodAccordingToFunctionalPurpose = .established ∧
        f.includesDiscardingAndQuantityReductionOrQualityDeclineDueToIrrationalUse = .established) := by
  unfold art2Waste
  simp only [FactStatus.and_eq_established_iff]

theorem art2_waste_negated_iff (f : Art2WasteFacts) :
    art2Waste.expected f = .negated ↔
      (f.foodWasteMeansFailureToRationallyUtilizeSafelyEdibleOrDrinkableFoodAccordingToFunctionalPurpose = .negated ∨
        f.includesDiscardingAndQuantityReductionOrQualityDeclineDueToIrrationalUse = .negated) := by
  unfold art2Waste
  simp only [FactStatus.and_eq_negated_iff]

theorem art2_waste_edges :
    art2Waste.expected ⟨.established, .established⟩ = .established ∧
    art2Waste.expected ⟨.negated, .established⟩ = .negated ∧
    art2Waste.expected ⟨.established, .negated⟩ = .negated ∧
    art2Waste.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art3SavingFacts where
  statePracticesStrictEconomy : FactStatus
  stateOpposesWaste : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3Saving :
    LegalModel (Art3SavingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 3 "1"
       "国家厉行节约，反对浪费。"
     methods := [.literal]
     conclusion := "厉行节约 ∧ 反对浪费 两项均成立 → 第3条第1款要求成立。"
     scopeNote := "只核第3条第1款厉行节约与反对浪费：国家政策宣示的认定由外部事实或有权解释核定。"
     externalFacts := ["是否厉行节约", "是否反对浪费"] },
   fun f =>
     f.statePracticesStrictEconomy.and
       f.stateOpposesWaste⟩

theorem art3_saving_iff (f : Art3SavingFacts) :
    art3Saving.expected f = .established ↔
      (f.statePracticesStrictEconomy = .established ∧ f.stateOpposesWaste = .established) := by
  unfold art3Saving
  simp only [FactStatus.and_eq_established_iff]

theorem art3_saving_negated_iff (f : Art3SavingFacts) :
    art3Saving.expected f = .negated ↔
      (f.statePracticesStrictEconomy = .negated ∨ f.stateOpposesWaste = .negated) := by
  unfold art3Saving
  simp only [FactStatus.and_eq_negated_iff]

theorem art3_saving_edges :
    art3Saving.expected ⟨.established, .established⟩ = .established ∧
    art3Saving.expected ⟨.negated, .established⟩ = .negated ∧
    art3Saving.expected ⟨.established, .negated⟩ = .negated ∧
    art3Saving.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art3PrinciplesFacts where
  adheresToPrinciplesOfMultiProngedPrecisePoliciesScientificManagementAndSocialCoGovernance : FactStatus
  adoptsTechnicallyFeasibleAndEconomicallyReasonableMeasures : FactStatus
  preventsAndReducesFoodWaste : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3Principles :
    LegalModel (Art3PrinciplesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 3 "2"
       "国家坚持多措并举、精准施策、科学管理、社会共治的原则，采取技术上可行、经济上合理的措施防止和减少食品浪费。"
     methods := [.literal]
     conclusion := "坚持四项原则 ∧ 采取技术上可行经济上合理措施 ∧ 防止和减少食品浪费 三项全部成立 → 第3条第2款要求成立。"
     scopeNote := "只核第3条第2款原则与措施：多措并举、精准施策、科学管理、社会共治及技术经济可行合理措施的认定由外部事实或有权解释核定；四项原则在本模块合并为一项事实，具体要素另由有权解释核定。"
     externalFacts := ["是否坚持多措并举、精准施策、科学管理、社会共治的原则", "是否采取技术上可行、经济上合理的措施", "是否防止和减少食品浪费"] },
   fun f =>
     f.adheresToPrinciplesOfMultiProngedPrecisePoliciesScientificManagementAndSocialCoGovernance.and
       (f.adoptsTechnicallyFeasibleAndEconomicallyReasonableMeasures.and
         f.preventsAndReducesFoodWaste)⟩

theorem art3_principles_iff (f : Art3PrinciplesFacts) :
    art3Principles.expected f = .established ↔
      (f.adheresToPrinciplesOfMultiProngedPrecisePoliciesScientificManagementAndSocialCoGovernance = .established ∧
        f.adoptsTechnicallyFeasibleAndEconomicallyReasonableMeasures = .established ∧
        f.preventsAndReducesFoodWaste = .established) := by
  unfold art3Principles
  simp only [FactStatus.and_eq_established_iff]

theorem art3_principles_negated_iff (f : Art3PrinciplesFacts) :
    art3Principles.expected f = .negated ↔
      (f.adheresToPrinciplesOfMultiProngedPrecisePoliciesScientificManagementAndSocialCoGovernance = .negated ∨
        f.adoptsTechnicallyFeasibleAndEconomicallyReasonableMeasures = .negated ∨
        f.preventsAndReducesFoodWaste = .negated) := by
  unfold art3Principles
  simp only [FactStatus.and_eq_negated_iff]

theorem art3_principles_edges :
    art3Principles.expected ⟨.established, .established, .established⟩ = .established ∧
    art3Principles.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art3Principles.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art3Principles.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art3Principles.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art3ConsumptionFacts where
  advocatesCivilizedHealthyResourceSavingAndEnvironmentProtectingConsumptionPatterns : FactStatus
  advocatesSimpleModerateGreenAndLowCarbonLifestyle : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3Consumption :
    LegalModel (Art3ConsumptionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 3 "3"
       "国家倡导文明、健康、节约资源、保护环境的消费方式，提倡简约适度、绿色低碳的生活方式。"
     methods := [.literal]
     conclusion := "倡导文明健康节约资源保护环境消费方式 ∧ 提倡简约适度绿色低碳生活方式 两项均成立 → 第3条第3款要求成立。"
     scopeNote := "只核第3条第3款消费方式与生活方式倡导：文明健康节约资源保护环境及简约适度绿色低碳的认定由外部事实或有权解释核定。"
     externalFacts := ["是否倡导文明、健康、节约资源、保护环境的消费方式", "是否提倡简约适度、绿色低碳的生活方式"] },
   fun f =>
     f.advocatesCivilizedHealthyResourceSavingAndEnvironmentProtectingConsumptionPatterns.and
       f.advocatesSimpleModerateGreenAndLowCarbonLifestyle⟩

theorem art3_consumption_iff (f : Art3ConsumptionFacts) :
    art3Consumption.expected f = .established ↔
      (f.advocatesCivilizedHealthyResourceSavingAndEnvironmentProtectingConsumptionPatterns = .established ∧
        f.advocatesSimpleModerateGreenAndLowCarbonLifestyle = .established) := by
  unfold art3Consumption
  simp only [FactStatus.and_eq_established_iff]

theorem art3_consumption_negated_iff (f : Art3ConsumptionFacts) :
    art3Consumption.expected f = .negated ↔
      (f.advocatesCivilizedHealthyResourceSavingAndEnvironmentProtectingConsumptionPatterns = .negated ∨
        f.advocatesSimpleModerateGreenAndLowCarbonLifestyle = .negated) := by
  unfold art3Consumption
  simp only [FactStatus.and_eq_negated_iff]

theorem art3_consumption_edges :
    art3Consumption.expected ⟨.established, .established⟩ = .established ∧
    art3Consumption.expected ⟨.negated, .established⟩ = .negated ∧
    art3Consumption.expected ⟨.established, .negated⟩ = .negated ∧
    art3Consumption.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art4LeadershipFacts where
  strengthensLeadershipOverAntiFoodWasteWork : FactStatus
  determinesAntiFoodWasteObjectivesAndTasks : FactStatus
  establishesSoundAntiFoodWasteWorkMechanism : FactStatus
  organizesMonitoringInvestigationAnalysisAndEvaluationOfFoodWaste : FactStatus
  strengthensSupervisionAndManagement : FactStatus
  promotesAntiFoodWasteWork : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4Leadership :
    LegalModel (Art4LeadershipFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 4 "1"
       "各级人民政府应当加强对反食品浪费工作的领导，确定反食品浪费目标任务，建立健全反食品浪费工作机制，组织对食品浪费情况进行监测、调查、分析和评估，加强监督管理，推进反食品浪费工作。"
     methods := [.literal]
     conclusion := "第4条第1款六项任务全部成立的，第1款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第4条第1款各级人民政府六项任务：领导、目标任务、工作机制、监测调查分析评估、监督管理及推进工作的认定由外部事实或有权解释核定。"
     externalFacts := ["是否加强对反食品浪费工作的领导", "是否确定反食品浪费目标任务", "是否建立健全反食品浪费工作机制", "是否组织对食品浪费情况进行监测、调查、分析和评估", "是否加强监督管理", "是否推进反食品浪费工作"] },
   fun f =>
     (((f.strengthensLeadershipOverAntiFoodWasteWork.and
        f.determinesAntiFoodWasteObjectivesAndTasks).and
        (f.establishesSoundAntiFoodWasteWorkMechanism.and
          f.organizesMonitoringInvestigationAnalysisAndEvaluationOfFoodWaste)).and
        (f.strengthensSupervisionAndManagement.and
          f.promotesAntiFoodWasteWork))⟩

theorem art4_leadership_iff (f : Art4LeadershipFacts) :
    art4Leadership.expected f = .established ↔
      (f.strengthensLeadershipOverAntiFoodWasteWork = .established ∧
        f.determinesAntiFoodWasteObjectivesAndTasks = .established ∧
        f.establishesSoundAntiFoodWasteWorkMechanism = .established ∧
        f.organizesMonitoringInvestigationAnalysisAndEvaluationOfFoodWaste = .established ∧
        f.strengthensSupervisionAndManagement = .established ∧
        f.promotesAntiFoodWasteWork = .established) := by
  unfold art4Leadership
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art4_leadership_negated_iff (f : Art4LeadershipFacts) :
    art4Leadership.expected f = .negated ↔
      (f.strengthensLeadershipOverAntiFoodWasteWork = .negated ∨
        f.determinesAntiFoodWasteObjectivesAndTasks = .negated ∨
        f.establishesSoundAntiFoodWasteWorkMechanism = .negated ∨
        f.organizesMonitoringInvestigationAnalysisAndEvaluationOfFoodWaste = .negated ∨
        f.strengthensSupervisionAndManagement = .negated ∨
        f.promotesAntiFoodWasteWork = .negated) := by
  unfold art4Leadership
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art4_leadership_edges :
    art4Leadership.expected ⟨.established, .established, .established, .established, .established, .established⟩ = .established ∧
    art4Leadership.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art4Leadership.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art4Leadership.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art4Leadership.expected ⟨.established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art4Leadership.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art4Leadership.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art4Leadership.expected ⟨.undetermined, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art4DisclosureFacts where
  countyLevelAndAboveLocalGovernmentsAnnuallyDiscloseSituationToSociety : FactStatus
  proposesMeasuresToStrengthenAntiFoodWaste : FactStatus
  continuouslyPromotesSocietyWideAntiFoodWaste : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4Disclosure :
    LegalModel (Art4DisclosureFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 4 "2"
       "县级以上地方人民政府应当每年向社会公布反食品浪费情况，提出加强反食品浪费措施，持续推动全社会反食品浪费。"
     methods := [.literal]
     conclusion := "第4条第2款三项任务全部成立的，第2款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第4条第2款县级以上地方人民政府三项任务：每年公布情况、提出措施及持续推动全社会反食品浪费的认定由外部事实或有权解释核定。"
     externalFacts := ["是否每年向社会公布反食品浪费情况", "是否提出加强反食品浪费措施", "是否持续推动全社会反食品浪费"] },
   fun f =>
     (f.countyLevelAndAboveLocalGovernmentsAnnuallyDiscloseSituationToSociety.and
        f.proposesMeasuresToStrengthenAntiFoodWaste).and
        f.continuouslyPromotesSocietyWideAntiFoodWaste⟩

theorem art4_disclosure_iff (f : Art4DisclosureFacts) :
    art4Disclosure.expected f = .established ↔
      (f.countyLevelAndAboveLocalGovernmentsAnnuallyDiscloseSituationToSociety = .established ∧
        f.proposesMeasuresToStrengthenAntiFoodWaste = .established ∧
        f.continuouslyPromotesSocietyWideAntiFoodWaste = .established) := by
  unfold art4Disclosure
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art4_disclosure_negated_iff (f : Art4DisclosureFacts) :
    art4Disclosure.expected f = .negated ↔
      (f.countyLevelAndAboveLocalGovernmentsAnnuallyDiscloseSituationToSociety = .negated ∨
        f.proposesMeasuresToStrengthenAntiFoodWaste = .negated ∨
        f.continuouslyPromotesSocietyWideAntiFoodWaste = .negated) := by
  unfold art4Disclosure
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art4_disclosure_edges :
    art4Disclosure.expected ⟨.established, .established, .established⟩ = .established ∧
    art4Disclosure.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art4Disclosure.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art4Disclosure.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art4Disclosure.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art5DevelopmentFacts where
  ndrcStrengthensOrganizationAndCoordination : FactStatus
  ndrcWithRelevantDepartmentsAnnuallyAnalyzesAndEvaluatesFoodWaste : FactStatus
  overallDeploysAntiFoodWasteWorkAndProposesMeasuresAndOpinions : FactStatus
  relevantDepartmentsImplementMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5Development :
    LegalModel (Art5DevelopmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 5 "1"
       "国务院发展改革部门应当加强对全国反食品浪费工作的组织协调；会同国务院有关部门每年分析评估食品浪费情况，整体部署反食品浪费工作，提出相关工作措施和意见，由各有关部门落实。"
     methods := [.literal]
     conclusion := "第5条第1款四项任务全部成立的，第1款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第5条第1款国务院发展改革部门职责：组织协调、年度分析评估、整体部署、提出措施意见及部门落实的认定由外部事实或有权解释核定。"
     externalFacts := ["是否加强对全国反食品浪费工作的组织协调", "是否会同国务院有关部门每年分析评估食品浪费情况", "是否整体部署反食品浪费工作并提出相关工作措施和意见", "各有关部门是否落实"] },
   fun f =>
     (f.ndrcStrengthensOrganizationAndCoordination.and
        f.ndrcWithRelevantDepartmentsAnnuallyAnalyzesAndEvaluatesFoodWaste).and
        (f.overallDeploysAntiFoodWasteWorkAndProposesMeasuresAndOpinions.and
          f.relevantDepartmentsImplementMeasures)⟩

theorem art5_development_iff (f : Art5DevelopmentFacts) :
    art5Development.expected f = .established ↔
      (f.ndrcStrengthensOrganizationAndCoordination = .established ∧
        f.ndrcWithRelevantDepartmentsAnnuallyAnalyzesAndEvaluatesFoodWaste = .established ∧
        f.overallDeploysAntiFoodWasteWorkAndProposesMeasuresAndOpinions = .established ∧
        f.relevantDepartmentsImplementMeasures = .established) := by
  unfold art5Development
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art5_development_negated_iff (f : Art5DevelopmentFacts) :
    art5Development.expected f = .negated ↔
      (f.ndrcStrengthensOrganizationAndCoordination = .negated ∨
        f.ndrcWithRelevantDepartmentsAnnuallyAnalyzesAndEvaluatesFoodWaste = .negated ∨
        f.overallDeploysAntiFoodWasteWorkAndProposesMeasuresAndOpinions = .negated ∨
        f.relevantDepartmentsImplementMeasures = .negated) := by
  unfold art5Development
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art5_development_edges :
    art5Development.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art5Development.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art5Development.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art5Development.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art5Development.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art5Development.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art5CommerceFacts where
  strengthensCateringIndustryManagement : FactStatus
  establishesIndustryStandardsAndServiceNorms : FactStatus
  withMarketSupervisionDepartmentEstablishesCateringAntiFoodWasteSystemNorms : FactStatus
  encouragesCateringOperatorsToProvidePortionServiceAndDiscloseSituation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5Commerce :
    LegalModel (Art5CommerceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 5 "2"
       "国务院商务主管部门应当加强对餐饮行业的管理，建立健全行业标准、服务规范；会同国务院市场监督管理部门等建立餐饮行业反食品浪费制度规范，采取措施鼓励餐饮服务经营者提供分餐服务、向社会公开其反食品浪费情况。"
     methods := [.literal]
     conclusion := "第5条第2款四项任务全部成立的，第2款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第5条第2款国务院商务主管部门职责：餐饮行业管理、行业标准服务规范、反食品浪费制度规范及鼓励分餐公开情况的认定由外部事实或有权解释核定。"
     externalFacts := ["是否加强对餐饮行业的管理", "是否建立健全行业标准、服务规范", "是否会同国务院市场监督管理部门等建立餐饮行业反食品浪费制度规范", "是否采取措施鼓励餐饮服务经营者提供分餐服务、向社会公开其反食品浪费情况"] },
   fun f =>
     (f.strengthensCateringIndustryManagement.and
        f.establishesIndustryStandardsAndServiceNorms).and
        (f.withMarketSupervisionDepartmentEstablishesCateringAntiFoodWasteSystemNorms.and
          f.encouragesCateringOperatorsToProvidePortionServiceAndDiscloseSituation)⟩

theorem art5_commerce_iff (f : Art5CommerceFacts) :
    art5Commerce.expected f = .established ↔
      (f.strengthensCateringIndustryManagement = .established ∧
        f.establishesIndustryStandardsAndServiceNorms = .established ∧
        f.withMarketSupervisionDepartmentEstablishesCateringAntiFoodWasteSystemNorms = .established ∧
        f.encouragesCateringOperatorsToProvidePortionServiceAndDiscloseSituation = .established) := by
  unfold art5Commerce
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art5_commerce_negated_iff (f : Art5CommerceFacts) :
    art5Commerce.expected f = .negated ↔
      (f.strengthensCateringIndustryManagement = .negated ∨
        f.establishesIndustryStandardsAndServiceNorms = .negated ∨
        f.withMarketSupervisionDepartmentEstablishesCateringAntiFoodWasteSystemNorms = .negated ∨
        f.encouragesCateringOperatorsToProvidePortionServiceAndDiscloseSituation = .negated) := by
  unfold art5Commerce
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art5_commerce_edges :
    art5Commerce.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art5Commerce.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art5Commerce.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art5Commerce.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art5Commerce.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art5Commerce.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art5MarketFacts where
  strengthensSupervisionOverFoodOperatorsAntiFoodWasteSituation : FactStatus
  urgesFoodOperatorsToImplementAntiFoodWasteMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5Market :
    LegalModel (Art5MarketFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 5 "3"
       "国务院市场监督管理部门应当加强对食品生产经营者反食品浪费情况的监督，督促食品生产经营者落实反食品浪费措施。"
     methods := [.literal]
     conclusion := "加强监督 ∧ 督促落实反食品浪费措施 两项均成立 → 第5条第3款要求成立。"
     scopeNote := "只核第5条第3款国务院市场监督管理部门职责：对食品生产经营者反食品浪费情况监督及督促落实措施的认定由外部事实或有权解释核定。"
     externalFacts := ["是否加强对食品生产经营者反食品浪费情况的监督", "是否督促食品生产经营者落实反食品浪费措施"] },
   fun f =>
     f.strengthensSupervisionOverFoodOperatorsAntiFoodWasteSituation.and
       f.urgesFoodOperatorsToImplementAntiFoodWasteMeasures⟩

theorem art5_market_iff (f : Art5MarketFacts) :
    art5Market.expected f = .established ↔
      (f.strengthensSupervisionOverFoodOperatorsAntiFoodWasteSituation = .established ∧
        f.urgesFoodOperatorsToImplementAntiFoodWasteMeasures = .established) := by
  unfold art5Market
  simp only [FactStatus.and_eq_established_iff]

theorem art5_market_negated_iff (f : Art5MarketFacts) :
    art5Market.expected f = .negated ↔
      (f.strengthensSupervisionOverFoodOperatorsAntiFoodWasteSituation = .negated ∨
        f.urgesFoodOperatorsToImplementAntiFoodWasteMeasures = .negated) := by
  unfold art5Market
  simp only [FactStatus.and_eq_negated_iff]

theorem art5_market_edges :
    art5Market.expected ⟨.established, .established⟩ = .established ∧
    art5Market.expected ⟨.negated, .established⟩ = .negated ∧
    art5Market.expected ⟨.established, .negated⟩ = .negated ∧
    art5Market.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art5GrainFacts where
  strengthensGrainSavingAndLossReductionManagementInStorageAndCirculation : FactStatus
  organizesImplementationOfGrainStorageTransportationAndProcessingStandards : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5Grain :
    LegalModel (Art5GrainFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 5 "4"
       "国家粮食和物资储备部门应当加强粮食仓储流通过程中的节粮减损管理，会同国务院有关部门组织实施粮食储存、运输、加工标准。"
     methods := [.literal]
     conclusion := "加强粮食仓储流通节粮减损管理 ∧ 会同有关部门组织实施储存运输加工标准 两项均成立 → 第5条第4款要求成立。"
     scopeNote := "只核第5条第4款国家粮食和物资储备部门职责：仓储流通节粮减损管理及储存运输加工标准组织实施的认定由外部事实或有权解释核定。"
     externalFacts := ["是否加强粮食仓储流通过程中的节粮减损管理", "是否会同国务院有关部门组织实施粮食储存、运输、加工标准"] },
   fun f =>
     f.strengthensGrainSavingAndLossReductionManagementInStorageAndCirculation.and
       f.organizesImplementationOfGrainStorageTransportationAndProcessingStandards⟩

theorem art5_grain_iff (f : Art5GrainFacts) :
    art5Grain.expected f = .established ↔
      (f.strengthensGrainSavingAndLossReductionManagementInStorageAndCirculation = .established ∧
        f.organizesImplementationOfGrainStorageTransportationAndProcessingStandards = .established) := by
  unfold art5Grain
  simp only [FactStatus.and_eq_established_iff]

theorem art5_grain_negated_iff (f : Art5GrainFacts) :
    art5Grain.expected f = .negated ↔
      (f.strengthensGrainSavingAndLossReductionManagementInStorageAndCirculation = .negated ∨
        f.organizesImplementationOfGrainStorageTransportationAndProcessingStandards = .negated) := by
  unfold art5Grain
  simp only [FactStatus.and_eq_negated_iff]

theorem art5_grain_edges :
    art5Grain.expected ⟨.established, .established⟩ = .established ∧
    art5Grain.expected ⟨.negated, .established⟩ = .negated ∧
    art5Grain.expected ⟨.established, .negated⟩ = .negated ∧
    art5Grain.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art5OtherFacts where
  takesMeasuresAccordingToThisLawAndStateCouncilResponsibilities : FactStatus
  carriesOutAntiFoodWasteWork : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5Other :
    LegalModel (Art5OtherFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 5 "5"
       "国务院有关部门依照本法和国务院规定的职责，采取措施开展反食品浪费工作。"
     methods := [.literal]
     conclusion := "依照本法和国务院规定职责采取措施 ∧ 开展反食品浪费工作 两项均成立 → 第5条第5款要求成立。"
     scopeNote := "只核第5条第5款国务院有关部门一般职责：依照本法和国务院规定职责采取措施开展反食品浪费工作的认定由外部事实或有权解释核定。"
     externalFacts := ["是否依照本法和国务院规定的职责采取措施", "是否开展反食品浪费工作"] },
   fun f =>
     f.takesMeasuresAccordingToThisLawAndStateCouncilResponsibilities.and
       f.carriesOutAntiFoodWasteWork⟩

theorem art5_other_iff (f : Art5OtherFacts) :
    art5Other.expected f = .established ↔
      (f.takesMeasuresAccordingToThisLawAndStateCouncilResponsibilities = .established ∧
        f.carriesOutAntiFoodWasteWork = .established) := by
  unfold art5Other
  simp only [FactStatus.and_eq_established_iff]

theorem art5_other_negated_iff (f : Art5OtherFacts) :
    art5Other.expected f = .negated ↔
      (f.takesMeasuresAccordingToThisLawAndStateCouncilResponsibilities = .negated ∨
        f.carriesOutAntiFoodWasteWork = .negated) := by
  unfold art5Other
  simp only [FactStatus.and_eq_negated_iff]

theorem art5_other_edges :
    art5Other.expected ⟨.established, .established⟩ = .established ∧
    art5Other.expected ⟨.negated, .established⟩ = .negated ∧
    art5Other.expected ⟨.established, .negated⟩ = .negated ∧
    art5Other.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art6OfficialFacts where
  refinesDiningNormsForOfficialReceptionsMeetingsAndTrainings : FactStatus
  strengthensManagement : FactStatus
  takesLeadInPracticingEconomy : FactStatus
  opposesWaste : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6Official :
    LegalModel (Art6OfficialFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 6 "1"
       "机关、人民团体、国有企业事业单位应当按照国家有关规定，细化完善公务接待、会议、培训等公务活动用餐规范，加强管理，带头厉行节约，反对浪费。"
     methods := [.literal]
     conclusion := "第6条第1款四项要求全部成立的，第1款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第6条第1款机关、人民团体、国有企业事业单位四项要求：公务活动用餐规范、加强管理、带头节约及反对浪费的认定由外部事实或有权解释核定。"
     externalFacts := ["是否细化完善公务接待、会议、培训等公务活动用餐规范", "是否加强管理", "是否带头厉行节约", "是否反对浪费"] },
   fun f =>
     (f.refinesDiningNormsForOfficialReceptionsMeetingsAndTrainings.and
        f.strengthensManagement).and
        (f.takesLeadInPracticingEconomy.and
          f.opposesWaste)⟩

theorem art6_official_iff (f : Art6OfficialFacts) :
    art6Official.expected f = .established ↔
      (f.refinesDiningNormsForOfficialReceptionsMeetingsAndTrainings = .established ∧
        f.strengthensManagement = .established ∧
        f.takesLeadInPracticingEconomy = .established ∧
        f.opposesWaste = .established) := by
  unfold art6Official
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art6_official_negated_iff (f : Art6OfficialFacts) :
    art6Official.expected f = .negated ↔
      (f.refinesDiningNormsForOfficialReceptionsMeetingsAndTrainings = .negated ∨
        f.strengthensManagement = .negated ∨
        f.takesLeadInPracticingEconomy = .negated ∨
        f.opposesWaste = .negated) := by
  unfold art6Official
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art6_official_edges :
    art6Official.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art6Official.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art6Official.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art6Official.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art6Official.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art6Official.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art6DiningFacts where
  officialActivitiesRequireDiningArrangement : FactStatus
  arrangesDiningQuantityAndFormFrugallyAccordingToActualCircumstances : FactStatus
  doesNotExceedPrescribedStandards : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6Dining :
    LegalModel (Art6DiningFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 6 "2"
       "公务活动需要安排用餐的，应当根据实际情况，节俭安排用餐数量、形式，不得超过规定的标准。"
     methods := [.literal]
     conclusion := "公务活动需要安排用餐的，须根据实际情况节俭安排用餐数量形式 ∧ 不得超过规定标准；不需要安排用餐视为未触发。"
     scopeNote := "只核第6条第2款公务活动用餐安排：是否需要安排用餐、节俭安排数量形式及规定标准的认定由外部事实或有权解释核定。"
     externalFacts := ["公务活动是否需要安排用餐", "是否根据实际情况节俭安排用餐数量、形式", "是否超过规定的标准"] },
   fun f =>
     f.officialActivitiesRequireDiningArrangement.not.or
       (f.arrangesDiningQuantityAndFormFrugallyAccordingToActualCircumstances.and
         f.doesNotExceedPrescribedStandards.not)⟩

theorem art6_dining_iff (f : Art6DiningFacts) :
    art6Dining.expected f = .established ↔
      (f.officialActivitiesRequireDiningArrangement = .negated ∨
        (f.arrangesDiningQuantityAndFormFrugallyAccordingToActualCircumstances = .established ∧
          f.doesNotExceedPrescribedStandards = .negated)) := by
  unfold art6Dining
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff]

theorem art6_dining_negated_iff (f : Art6DiningFacts) :
    art6Dining.expected f = .negated ↔
      (f.officialActivitiesRequireDiningArrangement = .established ∧
        (f.arrangesDiningQuantityAndFormFrugallyAccordingToActualCircumstances = .negated ∨
          f.doesNotExceedPrescribedStandards = .established)) := by
  unfold art6Dining
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_negated_iff]

theorem art6_dining_edges :
    art6Dining.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art6Dining.expected ⟨.established, .established, .negated⟩ = .established ∧
    art6Dining.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art6Dining.expected ⟨.established, .established, .established⟩ = .negated ∧
    art6Dining.expected ⟨.undetermined, .established, .negated⟩ = .established ∧
    art6Dining.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art1.reading.source.provision.article.base, art1.reading.source.provision.paragraph),
     (art2Food.reading.source.provision.article.base, art2Food.reading.source.provision.paragraph),
     (art2Waste.reading.source.provision.article.base, art2Waste.reading.source.provision.paragraph),
     (art3Saving.reading.source.provision.article.base, art3Saving.reading.source.provision.paragraph),
     (art3Principles.reading.source.provision.article.base, art3Principles.reading.source.provision.paragraph),
     (art3Consumption.reading.source.provision.article.base, art3Consumption.reading.source.provision.paragraph),
     (art4Leadership.reading.source.provision.article.base, art4Leadership.reading.source.provision.paragraph),
     (art4Disclosure.reading.source.provision.article.base, art4Disclosure.reading.source.provision.paragraph),
     (art5Development.reading.source.provision.article.base, art5Development.reading.source.provision.paragraph),
     (art5Commerce.reading.source.provision.article.base, art5Commerce.reading.source.provision.paragraph),
     (art5Market.reading.source.provision.article.base, art5Market.reading.source.provision.paragraph),
     (art5Grain.reading.source.provision.article.base, art5Grain.reading.source.provision.paragraph),
     (art5Other.reading.source.provision.article.base, art5Other.reading.source.provision.paragraph),
     (art6Official.reading.source.provision.article.base, art6Official.reading.source.provision.paragraph),
     (art6Dining.reading.source.provision.article.base, art6Dining.reading.source.provision.paragraph)] =
      [(1, "1"), (2, "1"), (2, "2"), (3, "1"), (3, "2"), (3, "3"), (4, "1"), (4, "2"),
       (5, "1"), (5, "2"), (5, "3"), (5, "4"), (5, "5"), (6, "1"), (6, "2")] := rfl

end CnLaw.Semantics.FoodWaste.GeneralProvisions
