import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反食品浪费法》第七条、第九条、第十一条至第十六条：防止食品浪费主体措施与标准

现行《中华人民共和国反食品浪费法》（`cn_04_074`，2021-04-29 通过并施行）本批次覆盖：
- 第七条：餐饮服务经营者防止食品浪费五项措施、禁止诱导误导超量点餐、菜单信息与餐具打包服务、奖励收费规则、信息化科学管理；
- 第九条：学校及学校食堂、校外供餐单位监测评估、管理、引进退出与精细化管理；
- 第十一条：旅游经营者、旅行社及导游引导文明节俭用餐、质量标准等级评定；
- 第十二条：超市、商场等食品经营者日常检查与临近保质期食品管理；
- 第十三条：各级政府反对铺张浪费、形成节约氛围及婚丧嫁娶等用餐组织者参加者适度备餐点餐；
- 第十四条：个人消费理念与合理点餐取餐、家庭良好习惯与按需采购储存制作；
- 第十五条：国家完善粮食等标准、推广新工艺降低损耗及食品生产经营者改善储运加工条件；
- 第十六条：标准制定修改考虑防止浪费、食品保质期科学合理设置与显著标注。

本模块不认定立法缺陷；各项措施、职责及标准认定的具体情况，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.FoodWaste.PreventionMeasures

open CnLaw CnLaw.Organization

@[legal_model] structure Art7MeasuresFacts where
  establishesFoodPurchaseStorageProcessingManagementAndStaffTrainingSystem : FactStatus
  providesConsumerAntiFoodWastePromptsAndSigns : FactStatus
  improvesCateringSupplyQualityWithStandardizedPortionsAndSmallPortionOptions : FactStatus
  incorporatesAntiFoodWasteIntoGroupDiningMenuDesignWithReasonableDishesAndStaples : FactStatus
  informsSelfServiceRulesAndProvidesDifferentTablewareWhileRemindingModerateTaking : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7Measures :
    LegalModel (Art7MeasuresFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 7 "1"
       "餐饮服务经营者应当采取下列措施，防止食品浪费：\n（一）建立健全食品采购、储存、加工管理制度，加强服务人员职业培训，将珍惜粮食、反对浪费纳入培训内容；\n（二）主动对消费者进行防止食品浪费提示提醒，在醒目位置张贴或者摆放反食品浪费标识，或者由服务人员提示说明，引导消费者按需适量点餐；\n（三）提升餐饮供给质量，按照标准规范制作食品，合理确定数量、分量，提供小份餐等不同规格选择；\n（四）提供团体用餐服务的，应当将防止食品浪费理念纳入菜单设计，按照用餐人数合理配置菜品、主食；\n（五）提供自助餐服务的，应当主动告知消费规则和防止食品浪费要求，提供不同规格餐具，提醒消费者适量取餐。"
     methods := [.literal]
     conclusion := "第7条第1款五项措施全部成立的，第1款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第7条第1款餐饮服务经营者五项措施：采购储存加工管理制度与培训、提示提醒标识、供给质量规格、团体用餐菜单配置、自助餐告知和餐具提醒的认定由外部事实或有权解释核定。"
     externalFacts := ["是否建立健全食品采购、储存、加工管理制度并加强培训", "是否主动对消费者进行防止食品浪费提示提醒", "是否提升餐饮供给质量并合理确定数量分量提供不同规格选择", "是否将防止食品浪费理念纳入菜单设计并合理配置菜品主食", "是否主动告知自助餐消费规则并提醒适量取餐"] },
   fun f =>
     (((f.establishesFoodPurchaseStorageProcessingManagementAndStaffTrainingSystem.and
        f.providesConsumerAntiFoodWastePromptsAndSigns).and
        (f.improvesCateringSupplyQualityWithStandardizedPortionsAndSmallPortionOptions.and
          f.incorporatesAntiFoodWasteIntoGroupDiningMenuDesignWithReasonableDishesAndStaples)).and
        f.informsSelfServiceRulesAndProvidesDifferentTablewareWhileRemindingModerateTaking)⟩

theorem art7_measures_iff (f : Art7MeasuresFacts) :
    art7Measures.expected f = .established ↔
      (f.establishesFoodPurchaseStorageProcessingManagementAndStaffTrainingSystem = .established ∧
        f.providesConsumerAntiFoodWastePromptsAndSigns = .established ∧
        f.improvesCateringSupplyQualityWithStandardizedPortionsAndSmallPortionOptions = .established ∧
        f.incorporatesAntiFoodWasteIntoGroupDiningMenuDesignWithReasonableDishesAndStaples = .established ∧
        f.informsSelfServiceRulesAndProvidesDifferentTablewareWhileRemindingModerateTaking = .established) := by
  unfold art7Measures
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art7_measures_negated_iff (f : Art7MeasuresFacts) :
    art7Measures.expected f = .negated ↔
      (f.establishesFoodPurchaseStorageProcessingManagementAndStaffTrainingSystem = .negated ∨
        f.providesConsumerAntiFoodWastePromptsAndSigns = .negated ∨
        f.improvesCateringSupplyQualityWithStandardizedPortionsAndSmallPortionOptions = .negated ∨
        f.incorporatesAntiFoodWasteIntoGroupDiningMenuDesignWithReasonableDishesAndStaples = .negated ∨
        f.informsSelfServiceRulesAndProvidesDifferentTablewareWhileRemindingModerateTaking = .negated) := by
  unfold art7Measures
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art7_measures_edges :
    art7Measures.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art7Measures.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art7Measures.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art7Measures.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art7Measures.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art7Measures.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art7Measures.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art7NoInducementFacts where
  doesNotInduceConsumersToExcessivelyOrder : FactStatus
  doesNotMisleadConsumersToExcessivelyOrder : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7NoInducement :
    LegalModel (Art7NoInducementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 7 "2"
       "餐饮服务经营者不得诱导、误导消费者超量点餐。"
     methods := [.literal]
     conclusion := "不得诱导消费者超量点餐 ∧ 不得误导消费者超量点餐 两项均成立 → 第7条第2款要求成立。"
     scopeNote := "只核第7条第2款禁止诱导误导超量点餐：诱导、误导及超量点餐的认定由外部事实或有权解释核定。"
     externalFacts := ["是否不得诱导消费者超量点餐", "是否不得误导消费者超量点餐"] },
   fun f =>
     f.doesNotInduceConsumersToExcessivelyOrder.and
       f.doesNotMisleadConsumersToExcessivelyOrder⟩

theorem art7_no_inducement_iff (f : Art7NoInducementFacts) :
    art7NoInducement.expected f = .established ↔
      (f.doesNotInduceConsumersToExcessivelyOrder = .established ∧
        f.doesNotMisleadConsumersToExcessivelyOrder = .established) := by
  unfold art7NoInducement
  simp only [FactStatus.and_eq_established_iff]

theorem art7_no_inducement_negated_iff (f : Art7NoInducementFacts) :
    art7NoInducement.expected f = .negated ↔
      (f.doesNotInduceConsumersToExcessivelyOrder = .negated ∨
        f.doesNotMisleadConsumersToExcessivelyOrder = .negated) := by
  unfold art7NoInducement
  simp only [FactStatus.and_eq_negated_iff]

theorem art7_no_inducement_edges :
    art7NoInducement.expected ⟨.established, .established⟩ = .established ∧
    art7NoInducement.expected ⟨.negated, .established⟩ = .negated ∧
    art7NoInducement.expected ⟨.established, .negated⟩ = .negated ∧
    art7NoInducement.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art7MenuInfoFacts where
  enrichesMenuInformationByMarkingPortionSizeSpecificationsAndSuggestedDiners : FactStatus
  providesOrderingPromptsToConsumers : FactStatus
  providesServingUtensilsAndPackagingServicesAccordingToNeeds : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7MenuInfo :
    LegalModel (Art7MenuInfoFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 7 "3"
       "餐饮服务经营者可以通过在菜单上标注食品分量、规格、建议消费人数等方式充实菜单信息，为消费者提供点餐提示，根据消费者需要提供公勺公筷和打包服务。"
     methods := [.literal]
     conclusion := "充实菜单信息 ∧ 提供点餐提示 ∧ 按需提供公勺公筷和打包服务 三项均成立 → 第7条第3款要求成立。"
     scopeNote := "只核第7条第3款菜单信息与餐具打包服务：“可以”为授权性规范；标注方式、点餐提示及公勺公筷打包服务的认定由外部事实或有权解释核定。"
     externalFacts := ["是否通过在菜单标注分量规格建议人数等方式充实菜单信息", "是否提供点餐提示", "是否根据消费者需要提供公勺公筷和打包服务"] },
   fun f =>
     (f.enrichesMenuInformationByMarkingPortionSizeSpecificationsAndSuggestedDiners.and
        f.providesOrderingPromptsToConsumers).and
        f.providesServingUtensilsAndPackagingServicesAccordingToNeeds⟩

theorem art7_menu_info_iff (f : Art7MenuInfoFacts) :
    art7MenuInfo.expected f = .established ↔
      (f.enrichesMenuInformationByMarkingPortionSizeSpecificationsAndSuggestedDiners = .established ∧
        f.providesOrderingPromptsToConsumers = .established ∧
        f.providesServingUtensilsAndPackagingServicesAccordingToNeeds = .established) := by
  unfold art7MenuInfo
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art7_menu_info_negated_iff (f : Art7MenuInfoFacts) :
    art7MenuInfo.expected f = .negated ↔
      (f.enrichesMenuInformationByMarkingPortionSizeSpecificationsAndSuggestedDiners = .negated ∨
        f.providesOrderingPromptsToConsumers = .negated ∨
        f.providesServingUtensilsAndPackagingServicesAccordingToNeeds = .negated) := by
  unfold art7MenuInfo
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art7_menu_info_edges :
    art7MenuInfo.expected ⟨.established, .established, .established⟩ = .established ∧
    art7MenuInfo.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art7MenuInfo.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art7MenuInfo.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art7MenuInfo.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art7RewardChargeFacts where
  mayRewardConsumersParticipatingInCleanPlateAction : FactStatus
  mayChargeKitchenWasteDisposalFeeFromConsumersCausingObviousWasteAndClearlyStateStandard : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7RewardCharge :
    LegalModel (Art7RewardChargeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 7 "4"
       "餐饮服务经营者可以对参与“光盘行动”的消费者给予奖励；也可以对造成明显浪费的消费者收取处理厨余垃圾的相应费用，收费标准应当明示。"
     methods := [.literal]
     conclusion := "可奖励光盘行动消费者 ∧ 可对明显浪费消费者收费并明示标准 两项均成立 → 第7条第4款要求成立。"
     scopeNote := "只核第7条第4款奖励与收费：两项“可以”为授权性规范；收费标准明示义务并入收费事实，具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否对参与光盘行动的消费者给予奖励", "是否对造成明显浪费的消费者收取厨余垃圾处理费用并明示收费标准"] },
   fun f =>
     f.mayRewardConsumersParticipatingInCleanPlateAction.and
       f.mayChargeKitchenWasteDisposalFeeFromConsumersCausingObviousWasteAndClearlyStateStandard⟩

theorem art7_reward_charge_iff (f : Art7RewardChargeFacts) :
    art7RewardCharge.expected f = .established ↔
      (f.mayRewardConsumersParticipatingInCleanPlateAction = .established ∧
        f.mayChargeKitchenWasteDisposalFeeFromConsumersCausingObviousWasteAndClearlyStateStandard = .established) := by
  unfold art7RewardCharge
  simp only [FactStatus.and_eq_established_iff]

theorem art7_reward_charge_negated_iff (f : Art7RewardChargeFacts) :
    art7RewardCharge.expected f = .negated ↔
      (f.mayRewardConsumersParticipatingInCleanPlateAction = .negated ∨
        f.mayChargeKitchenWasteDisposalFeeFromConsumersCausingObviousWasteAndClearlyStateStandard = .negated) := by
  unfold art7RewardCharge
  simp only [FactStatus.and_eq_negated_iff]

theorem art7_reward_charge_edges :
    art7RewardCharge.expected ⟨.established, .established⟩ = .established ∧
    art7RewardCharge.expected ⟨.negated, .established⟩ = .negated ∧
    art7RewardCharge.expected ⟨.established, .negated⟩ = .negated ∧
    art7RewardCharge.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art7DigitalFacts where
  mayUseInformationTechnologyToAnalyzeDiningDemand : FactStatus
  mayScientificallyManageProcurementTransportationStorageAndProcessingThroughCentralKitchenAndDistributionCenters : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7Digital :
    LegalModel (Art7DigitalFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 7 "5"
       "餐饮服务经营者可以运用信息化手段分析用餐需求，通过建设中央厨房、配送中心等措施，对食品采购、运输、储存、加工等进行科学管理。"
     methods := [.literal]
     conclusion := "可运用信息化分析用餐需求 ∧ 可通过中央厨房配送中心等科学管理采购运输储存加工 两项均成立 → 第7条第5款要求成立。"
     scopeNote := "只核第7条第5款信息化科学管理：授权性规范，具体措施与范围由外部事实或有权解释核定。"
     externalFacts := ["是否运用信息化手段分析用餐需求", "是否通过建设中央厨房、配送中心等措施对采购运输储存加工进行科学管理"] },
   fun f =>
     f.mayUseInformationTechnologyToAnalyzeDiningDemand.and
       f.mayScientificallyManageProcurementTransportationStorageAndProcessingThroughCentralKitchenAndDistributionCenters⟩

theorem art7_digital_iff (f : Art7DigitalFacts) :
    art7Digital.expected f = .established ↔
      (f.mayUseInformationTechnologyToAnalyzeDiningDemand = .established ∧
        f.mayScientificallyManageProcurementTransportationStorageAndProcessingThroughCentralKitchenAndDistributionCenters = .established) := by
  unfold art7Digital
  simp only [FactStatus.and_eq_established_iff]

theorem art7_digital_negated_iff (f : Art7DigitalFacts) :
    art7Digital.expected f = .negated ↔
      (f.mayUseInformationTechnologyToAnalyzeDiningDemand = .negated ∨
        f.mayScientificallyManageProcurementTransportationStorageAndProcessingThroughCentralKitchenAndDistributionCenters = .negated) := by
  unfold art7Digital
  simp only [FactStatus.and_eq_negated_iff]

theorem art7_digital_edges :
    art7Digital.expected ⟨.established, .established⟩ = .established ∧
    art7Digital.expected ⟨.negated, .established⟩ = .negated ∧
    art7Digital.expected ⟨.established, .negated⟩ = .negated ∧
    art7Digital.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art9SchoolFacts where
  monitorsAnalyzesAndEvaluatesNumberOfAndStructureOfDiners : FactStatus
  strengthensSchoolCanteenCateringServiceManagement : FactStatus
  establishesIntroductionAndExitMechanismForOffCampusMealProviders : FactStatus
  selectsBestOffCampusMealProvider : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art9School :
    LegalModel (Art9SchoolFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 9 "1"
       "学校应当对用餐人员数量、结构进行监测、分析和评估,加强学校食堂餐饮服务管理；选择校外供餐单位的，应当建立健全引进和退出机制，择优选择。"
     methods := [.literal]
     conclusion := "第9条第1款四项任务全部成立的，第1款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第9条第1款学校监测评估、食堂管理及校外供餐单位引进退出与择优：具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否对用餐人员数量、结构进行监测、分析和评估", "是否加强学校食堂餐饮服务管理", "选择校外供餐单位时是否建立健全引进和退出机制", "是否择优选择校外供餐单位"] },
   fun f =>
     (f.monitorsAnalyzesAndEvaluatesNumberOfAndStructureOfDiners.and
        f.strengthensSchoolCanteenCateringServiceManagement).and
        (f.establishesIntroductionAndExitMechanismForOffCampusMealProviders.and
          f.selectsBestOffCampusMealProvider)⟩

theorem art9_school_iff (f : Art9SchoolFacts) :
    art9School.expected f = .established ↔
      (f.monitorsAnalyzesAndEvaluatesNumberOfAndStructureOfDiners = .established ∧
        f.strengthensSchoolCanteenCateringServiceManagement = .established ∧
        f.establishesIntroductionAndExitMechanismForOffCampusMealProviders = .established ∧
        f.selectsBestOffCampusMealProvider = .established) := by
  unfold art9School
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art9_school_negated_iff (f : Art9SchoolFacts) :
    art9School.expected f = .negated ↔
      (f.monitorsAnalyzesAndEvaluatesNumberOfAndStructureOfDiners = .negated ∨
        f.strengthensSchoolCanteenCateringServiceManagement = .negated ∨
        f.establishesIntroductionAndExitMechanismForOffCampusMealProviders = .negated ∨
        f.selectsBestOffCampusMealProvider = .negated) := by
  unfold art9School
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art9_school_edges :
    art9School.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art9School.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art9School.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art9School.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art9School.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art9School.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art9CanteenFacts where
  strengthensRefinedManagementAndSuppliesMealsOnDemand : FactStatus
  improvesMealSupplyMethodsAndScientificNutritiousMealMatching : FactStatus
  enrichesDifferentSpecificationMealsAndTasteChoicesAndRegularlyListensToDinersOpinions : FactStatus
  guaranteesQualityOfDishesAndStapleFood : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art9Canteen :
    LegalModel (Art9CanteenFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 9 "2"
       "学校食堂、校外供餐单位应当加强精细化管理，按需供餐，改进供餐方式，科学营养配餐，丰富不同规格配餐和口味选择，定期听取用餐人员意见，保证菜品、主食质量。"
     methods := [.literal]
     conclusion := "第9条第2款四项要求全部成立的，第2款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第9条第2款学校食堂与校外供餐单位精细化管理、供餐配餐、规格口味及听取意见并保证质量：具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否加强精细化管理并按需供餐", "是否改进供餐方式并科学营养配餐", "是否丰富不同规格配餐和口味选择并定期听取用餐人员意见", "是否保证菜品、主食质量"] },
   fun f =>
     (f.strengthensRefinedManagementAndSuppliesMealsOnDemand.and
        f.improvesMealSupplyMethodsAndScientificNutritiousMealMatching).and
        (f.enrichesDifferentSpecificationMealsAndTasteChoicesAndRegularlyListensToDinersOpinions.and
          f.guaranteesQualityOfDishesAndStapleFood)⟩

theorem art9_canteen_iff (f : Art9CanteenFacts) :
    art9Canteen.expected f = .established ↔
      (f.strengthensRefinedManagementAndSuppliesMealsOnDemand = .established ∧
        f.improvesMealSupplyMethodsAndScientificNutritiousMealMatching = .established ∧
        f.enrichesDifferentSpecificationMealsAndTasteChoicesAndRegularlyListensToDinersOpinions = .established ∧
        f.guaranteesQualityOfDishesAndStapleFood = .established) := by
  unfold art9Canteen
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art9_canteen_negated_iff (f : Art9CanteenFacts) :
    art9Canteen.expected f = .negated ↔
      (f.strengthensRefinedManagementAndSuppliesMealsOnDemand = .negated ∨
        f.improvesMealSupplyMethodsAndScientificNutritiousMealMatching = .negated ∨
        f.enrichesDifferentSpecificationMealsAndTasteChoicesAndRegularlyListensToDinersOpinions = .negated ∨
        f.guaranteesQualityOfDishesAndStapleFood = .negated) := by
  unfold art9Canteen
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art9_canteen_edges :
    art9Canteen.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art9Canteen.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art9Canteen.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art9Canteen.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art9Canteen.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art9Canteen.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art11TourismFacts where
  guidesTouristsTowardCivilizedAndHealthyDining : FactStatus
  travelAgenciesAndGuidesArrangeGroupMealsReasonablyAndRemindModerateOrderingAndTaking : FactStatus
  includeTourOperatorsAntiFoodWasteWorkInQualityStandardGradeAssessmentIndicators : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11Tourism :
    LegalModel (Art11TourismFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 11 "1"
       "旅游经营者应当引导旅游者文明、健康用餐。旅行社及导游应当合理安排团队用餐，提醒旅游者适量点餐、取餐。有关行业应当将旅游经营者反食品浪费工作情况纳入相关质量标准等级评定指标。"
     methods := [.literal]
     conclusion := "第11条三项要求全部成立的，第11条要求成立；任一项不成立的不成立。"
     scopeNote := "只核第11条旅游经营者、旅行社及导游引导文明健康用餐和质量标准评定指标纳入：具体认定由外部事实或有权解释核定。"
     externalFacts := ["旅游经营者是否引导旅游者文明、健康用餐", "旅行社及导游是否合理安排团队用餐并提醒适量点餐、取餐", "有关行业是否将旅游经营者反食品浪费工作情况纳入质量标准等级评定指标"] },
   fun f =>
     (f.guidesTouristsTowardCivilizedAndHealthyDining.and
        f.travelAgenciesAndGuidesArrangeGroupMealsReasonablyAndRemindModerateOrderingAndTaking).and
        f.includeTourOperatorsAntiFoodWasteWorkInQualityStandardGradeAssessmentIndicators⟩

theorem art11_tourism_iff (f : Art11TourismFacts) :
    art11Tourism.expected f = .established ↔
      (f.guidesTouristsTowardCivilizedAndHealthyDining = .established ∧
        f.travelAgenciesAndGuidesArrangeGroupMealsReasonablyAndRemindModerateOrderingAndTaking = .established ∧
        f.includeTourOperatorsAntiFoodWasteWorkInQualityStandardGradeAssessmentIndicators = .established) := by
  unfold art11Tourism
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art11_tourism_negated_iff (f : Art11TourismFacts) :
    art11Tourism.expected f = .negated ↔
      (f.guidesTouristsTowardCivilizedAndHealthyDining = .negated ∨
        f.travelAgenciesAndGuidesArrangeGroupMealsReasonablyAndRemindModerateOrderingAndTaking = .negated ∨
        f.includeTourOperatorsAntiFoodWasteWorkInQualityStandardGradeAssessmentIndicators = .negated) := by
  unfold art11Tourism
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art11_tourism_edges :
    art11Tourism.expected ⟨.established, .established, .established⟩ = .established ∧
    art11Tourism.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art11Tourism.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art11Tourism.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art11Tourism.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art12RetailFacts where
  strengthensDailyInspectionOfFoodSoldBySupermarketsShoppingMallsAndSimilarFoodOperators : FactStatus
  classifiesNearExpiryFoodWithSpecialMarkingOrCentralizedDisplay : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art12Retail :
    LegalModel (Art12RetailFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 12 "1"
       "超市、商场等食品经营者应当对其经营的食品加强日常检查，对临近保质期的食品分类管理，作特别标示或者集中陈列出售。"
     methods := [.literal]
     conclusion := "加强日常检查 ∧ 对临近保质期食品分类管理并特别标示或集中陈列出售 两项均成立 → 第12条要求成立。"
     scopeNote := "只核第12条超市商场等食品经营者日常检查及临近保质期食品管理：具体认定由外部事实或有权解释核定；“等食品经营者”为不穷尽列举。"
     externalFacts := ["是否加强对其经营食品的日常检查", "是否对临近保质期食品分类管理并作特别标示或者集中陈列出售"] },
   fun f =>
     f.strengthensDailyInspectionOfFoodSoldBySupermarketsShoppingMallsAndSimilarFoodOperators.and
       f.classifiesNearExpiryFoodWithSpecialMarkingOrCentralizedDisplay⟩

theorem art12_retail_iff (f : Art12RetailFacts) :
    art12Retail.expected f = .established ↔
      (f.strengthensDailyInspectionOfFoodSoldBySupermarketsShoppingMallsAndSimilarFoodOperators = .established ∧
        f.classifiesNearExpiryFoodWithSpecialMarkingOrCentralizedDisplay = .established) := by
  unfold art12Retail
  simp only [FactStatus.and_eq_established_iff]

theorem art12_retail_negated_iff (f : Art12RetailFacts) :
    art12Retail.expected f = .negated ↔
      (f.strengthensDailyInspectionOfFoodSoldBySupermarketsShoppingMallsAndSimilarFoodOperators = .negated ∨
        f.classifiesNearExpiryFoodWithSpecialMarkingOrCentralizedDisplay = .negated) := by
  unfold art12Retail
  simp only [FactStatus.and_eq_negated_iff]

theorem art12_retail_edges :
    art12Retail.expected ⟨.established, .established⟩ = .established ∧
    art12Retail.expected ⟨.negated, .established⟩ = .negated ∧
    art12Retail.expected ⟨.established, .negated⟩ = .negated ∧
    art12Retail.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art13GovernmentsFacts where
  takesMeasuresToOpposeExtravaganceAndEncourageCivilizedAndFrugalEvents : FactStatus
  formsAtmosphereWhereWasteIsShamefulAndEconomyIsHonorable : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13Governments :
    LegalModel (Art13GovernmentsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 13 "1"
       "各级人民政府及其有关部门应当采取措施，反对铺张浪费，鼓励和推动文明、节俭举办活动，形成浪费可耻、节约为荣的氛围。"
     methods := [.literal]
     conclusion := "采取措施反对铺张浪费并鼓励节俭活动 ∧ 形成浪费可耻节约为荣氛围 两项均成立 → 第13条第1款要求成立。"
     scopeNote := "只核第13条第1款政府及部门反对铺张浪费、鼓励节俭活动与氛围形成：具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否采取措施反对铺张浪费、鼓励和推动文明节俭举办活动", "是否形成浪费可耻、节约为荣的氛围"] },
   fun f =>
     f.takesMeasuresToOpposeExtravaganceAndEncourageCivilizedAndFrugalEvents.and
       f.formsAtmosphereWhereWasteIsShamefulAndEconomyIsHonorable⟩

theorem art13_governments_iff (f : Art13GovernmentsFacts) :
    art13Governments.expected f = .established ↔
      (f.takesMeasuresToOpposeExtravaganceAndEncourageCivilizedAndFrugalEvents = .established ∧
        f.formsAtmosphereWhereWasteIsShamefulAndEconomyIsHonorable = .established) := by
  unfold art13Governments
  simp only [FactStatus.and_eq_established_iff]

theorem art13_governments_negated_iff (f : Art13GovernmentsFacts) :
    art13Governments.expected f = .negated ↔
      (f.takesMeasuresToOpposeExtravaganceAndEncourageCivilizedAndFrugalEvents = .negated ∨
        f.formsAtmosphereWhereWasteIsShamefulAndEconomyIsHonorable = .negated) := by
  unfold art13Governments
  simp only [FactStatus.and_eq_negated_iff]

theorem art13_governments_edges :
    art13Governments.expected ⟨.established, .established⟩ = .established ∧
    art13Governments.expected ⟨.negated, .established⟩ = .negated ∧
    art13Governments.expected ⟨.established, .negated⟩ = .negated ∧
    art13Governments.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art13DiningFacts where
  eventsSuchAsWeddingsFuneralsFriendAndFamilyGatheringsAndBusinessActivitiesRequireDining : FactStatus
  organizersAndParticipantsPrepareAndOrderMealsModerately : FactStatus
  dineCivilizedAndHealthily : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13Dining :
    LegalModel (Art13DiningFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 13 "2"
       "婚丧嫁娶、朋友和家庭聚会、商务活动等需要用餐的，组织者、参加者应当适度备餐、点餐，文明、健康用餐。"
     methods := [.literal]
     conclusion := "婚丧嫁娶等需要用餐的，组织者参加者须适度备餐点餐 ∧ 文明健康用餐；无需用餐视为未触发。"
     scopeNote := "只核第13条第2款婚丧嫁娶等用餐组织者参加者适度备餐点餐及文明健康用餐：具体认定由外部事实或有权解释核定。"
     externalFacts := ["婚丧嫁娶、朋友和家庭聚会、商务活动等是否需要用餐", "组织者、参加者是否适度备餐、点餐", "是否文明、健康用餐"] },
   fun f =>
     f.eventsSuchAsWeddingsFuneralsFriendAndFamilyGatheringsAndBusinessActivitiesRequireDining.not.or
       (f.organizersAndParticipantsPrepareAndOrderMealsModerately.and
         f.dineCivilizedAndHealthily)⟩

theorem art13_dining_iff (f : Art13DiningFacts) :
    art13Dining.expected f = .established ↔
      (f.eventsSuchAsWeddingsFuneralsFriendAndFamilyGatheringsAndBusinessActivitiesRequireDining = .negated ∨
        (f.organizersAndParticipantsPrepareAndOrderMealsModerately = .established ∧
          f.dineCivilizedAndHealthily = .established)) := by
  unfold art13Dining
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff]

theorem art13_dining_negated_iff (f : Art13DiningFacts) :
    art13Dining.expected f = .negated ↔
      (f.eventsSuchAsWeddingsFuneralsFriendAndFamilyGatheringsAndBusinessActivitiesRequireDining = .established ∧
        (f.organizersAndParticipantsPrepareAndOrderMealsModerately = .negated ∨
          f.dineCivilizedAndHealthily = .negated)) := by
  unfold art13Dining
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]

theorem art13_dining_edges :
    art13Dining.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art13Dining.expected ⟨.established, .established, .established⟩ = .established ∧
    art13Dining.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art13Dining.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art13Dining.expected ⟨.undetermined, .established, .established⟩ = .established ∧
    art13Dining.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art14IndividualFacts where
  establishesCivilizedHealthyRationalAndGreenConsumptionConcept : FactStatus
  ordersAndTakesFoodRationallyWhenEatingOutAccordingToHealthStatusDietaryHabitsAndNeeds : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14Individual :
    LegalModel (Art14IndividualFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 14 "1"
       "个人应当树立文明、健康、理性、绿色的消费理念，外出就餐时根据个人健康状况、饮食习惯和用餐需求合理点餐、取餐。"
     methods := [.literal]
     conclusion := "树立文明健康理性绿色消费理念 ∧ 外出就餐按健康状况饮食习惯和需求合理点餐取餐 → 第14条第1款要求成立。"
     scopeNote := "只核第14条第1款个人消费理念与合理点餐取餐：具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否树立文明、健康、理性、绿色的消费理念", "外出就餐时是否根据个人健康状况、饮食习惯和用餐需求合理点餐、取餐"] },
   fun f =>
     f.establishesCivilizedHealthyRationalAndGreenConsumptionConcept.and
       f.ordersAndTakesFoodRationallyWhenEatingOutAccordingToHealthStatusDietaryHabitsAndNeeds⟩

theorem art14_individual_iff (f : Art14IndividualFacts) :
    art14Individual.expected f = .established ↔
      (f.establishesCivilizedHealthyRationalAndGreenConsumptionConcept = .established ∧
        f.ordersAndTakesFoodRationallyWhenEatingOutAccordingToHealthStatusDietaryHabitsAndNeeds = .established) := by
  unfold art14Individual
  simp only [FactStatus.and_eq_established_iff]

theorem art14_individual_negated_iff (f : Art14IndividualFacts) :
    art14Individual.expected f = .negated ↔
      (f.establishesCivilizedHealthyRationalAndGreenConsumptionConcept = .negated ∨
        f.ordersAndTakesFoodRationallyWhenEatingOutAccordingToHealthStatusDietaryHabitsAndNeeds = .negated) := by
  unfold art14Individual
  simp only [FactStatus.and_eq_negated_iff]

theorem art14_individual_edges :
    art14Individual.expected ⟨.established, .established⟩ = .established ∧
    art14Individual.expected ⟨.negated, .established⟩ = .negated ∧
    art14Individual.expected ⟨.established, .negated⟩ = .negated ∧
    art14Individual.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art14FamilyFacts where
  cultivatesScientificHealthyAndWasteFreeHabitsOfUsingEverythingWell : FactStatus
  purchasesStoresAndPreparesFoodAccordingToActualDailyLifeNeeds : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14Family :
    LegalModel (Art14FamilyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 14 "2"
       "家庭及成员在家庭生活中，应当培养形成科学健康、物尽其用、防止浪费的良好习惯，按照日常生活实际需要采购、储存和制作食品。"
     methods := [.literal]
     conclusion := "培养科学健康物尽其用防止浪费良好习惯 ∧ 按日常生活实际需要采购储存制作食品 → 第14条第2款要求成立。"
     scopeNote := "只核第14条第2款家庭及成员良好习惯与按需采购储存制作食品：具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否培养形成科学健康、物尽其用、防止浪费的良好习惯", "是否按照日常生活实际需要采购、储存和制作食品"] },
   fun f =>
     f.cultivatesScientificHealthyAndWasteFreeHabitsOfUsingEverythingWell.and
       f.purchasesStoresAndPreparesFoodAccordingToActualDailyLifeNeeds⟩

theorem art14_family_iff (f : Art14FamilyFacts) :
    art14Family.expected f = .established ↔
      (f.cultivatesScientificHealthyAndWasteFreeHabitsOfUsingEverythingWell = .established ∧
        f.purchasesStoresAndPreparesFoodAccordingToActualDailyLifeNeeds = .established) := by
  unfold art14Family
  simp only [FactStatus.and_eq_established_iff]

theorem art14_family_negated_iff (f : Art14FamilyFacts) :
    art14Family.expected f = .negated ↔
      (f.cultivatesScientificHealthyAndWasteFreeHabitsOfUsingEverythingWell = .negated ∨
        f.purchasesStoresAndPreparesFoodAccordingToActualDailyLifeNeeds = .negated) := by
  unfold art14Family
  simp only [FactStatus.and_eq_negated_iff]

theorem art14_family_edges :
    art14Family.expected ⟨.established, .established⟩ = .established ∧
    art14Family.expected ⟨.negated, .established⟩ = .negated ∧
    art14Family.expected ⟨.established, .negated⟩ = .negated ∧
    art14Family.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art15StateFacts where
  improvesStandardsForProductionStorageTransportationAndProcessingOfGrainAndOtherEdibleAgriculturalProducts : FactStatus
  promotesNewTechnologiesProcessesAndEquipment : FactStatus
  guidesModerateProcessingAndComprehensiveUtilization : FactStatus
  reducesLosses : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art15State :
    LegalModel (Art15StateFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 15 "1"
       "国家完善粮食和其他食用农产品的生产、储存、运输、加工标准，推广使用新技术、新工艺、新设备，引导适度加工和综合利用，降低损耗。"
     methods := [.literal]
     conclusion := "第15条第1款四项任务全部成立的，第1款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第15条第1款国家标准、技术推广、适度加工与综合利用及降低损耗：具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否完善粮食和其他食用农产品的生产、储存、运输、加工标准", "是否推广使用新技术、新工艺、新设备", "是否引导适度加工和综合利用", "是否降低损耗"] },
   fun f =>
     (f.improvesStandardsForProductionStorageTransportationAndProcessingOfGrainAndOtherEdibleAgriculturalProducts.and
        f.promotesNewTechnologiesProcessesAndEquipment).and
        (f.guidesModerateProcessingAndComprehensiveUtilization.and
          f.reducesLosses)⟩

theorem art15_state_iff (f : Art15StateFacts) :
    art15State.expected f = .established ↔
      (f.improvesStandardsForProductionStorageTransportationAndProcessingOfGrainAndOtherEdibleAgriculturalProducts = .established ∧
        f.promotesNewTechnologiesProcessesAndEquipment = .established ∧
        f.guidesModerateProcessingAndComprehensiveUtilization = .established ∧
        f.reducesLosses = .established) := by
  unfold art15State
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art15_state_negated_iff (f : Art15StateFacts) :
    art15State.expected f = .negated ↔
      (f.improvesStandardsForProductionStorageTransportationAndProcessingOfGrainAndOtherEdibleAgriculturalProducts = .negated ∨
        f.promotesNewTechnologiesProcessesAndEquipment = .negated ∨
        f.guidesModerateProcessingAndComprehensiveUtilization = .negated ∨
        f.reducesLosses = .negated) := by
  unfold art15State
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art15_state_edges :
    art15State.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art15State.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art15State.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art15State.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art15State.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art15State.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art15OperatorFacts where
  improvesStorageTransportationAndProcessingConditionsToPreventDeteriorationAndReduceLosses : FactStatus
  improvesFoodProcessingUtilizationRate : FactStatus
  avoidsOverProcessingAndExcessiveUseOfRawMaterials : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art15Operator :
    LegalModel (Art15OperatorFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 15 "2"
       "食品生产经营者应当采取措施，改善食品储存、运输、加工条件，防止食品变质，降低储存、运输中的损耗；提高食品加工利用率，避免过度加工和过量使用原材料。"
     methods := [.literal]
     conclusion := "改善储运加工条件防止变质降低损耗 ∧ 提高加工利用率 ∧ 避免过度加工和过量使用原材料 → 第15条第2款要求成立。"
     scopeNote := "只核第15条第2款食品生产经营者储运加工管理与利用率、过度加工避免：具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否改善食品储存、运输、加工条件，防止食品变质并降低损耗", "是否提高食品加工利用率", "是否避免过度加工和过量使用原材料"] },
   fun f =>
     (f.improvesStorageTransportationAndProcessingConditionsToPreventDeteriorationAndReduceLosses.and
        f.improvesFoodProcessingUtilizationRate).and
        f.avoidsOverProcessingAndExcessiveUseOfRawMaterials⟩

theorem art15_operator_iff (f : Art15OperatorFacts) :
    art15Operator.expected f = .established ↔
      (f.improvesStorageTransportationAndProcessingConditionsToPreventDeteriorationAndReduceLosses = .established ∧
        f.improvesFoodProcessingUtilizationRate = .established ∧
        f.avoidsOverProcessingAndExcessiveUseOfRawMaterials = .established) := by
  unfold art15Operator
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art15_operator_negated_iff (f : Art15OperatorFacts) :
    art15Operator.expected f = .negated ↔
      (f.improvesStorageTransportationAndProcessingConditionsToPreventDeteriorationAndReduceLosses = .negated ∨
        f.improvesFoodProcessingUtilizationRate = .negated ∨
        f.avoidsOverProcessingAndExcessiveUseOfRawMaterials = .negated) := by
  unfold art15Operator
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art15_operator_edges :
    art15Operator.expected ⟨.established, .established, .established⟩ = .established ∧
    art15Operator.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art15Operator.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art15Operator.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art15Operator.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art16StandardsFacts where
  considersAntiFoodWasteAsImportantFactorWhenFormulatingAndRevisingStandards : FactStatus
  maximizesFoodWastePreventionOnPremiseOfEnsuringFoodSafety : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16Standards :
    LegalModel (Art16StandardsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 16 "1"
       "制定和修改有关国家标准、行业标准和地方标准，应当将防止食品浪费作为重要考虑因素，在保证食品安全的前提下，最大程度防止浪费。"
     methods := [.literal]
     conclusion := "将防止食品浪费作为重要考虑因素 ∧ 保证食品安全前提下最大程度防止浪费 → 第16条第1款要求成立。"
     scopeNote := "只核第16条第1款国家标准、行业标准、地方标准制定修改中的防止浪费考量：具体认定由外部事实或有权解释核定。"
     externalFacts := ["制定和修改有关国家标准、行业标准和地方标准是否将防止食品浪费作为重要考虑因素", "是否在保证食品安全的前提下最大程度防止浪费"] },
   fun f =>
     f.considersAntiFoodWasteAsImportantFactorWhenFormulatingAndRevisingStandards.and
       f.maximizesFoodWastePreventionOnPremiseOfEnsuringFoodSafety⟩

theorem art16_standards_iff (f : Art16StandardsFacts) :
    art16Standards.expected f = .established ↔
      (f.considersAntiFoodWasteAsImportantFactorWhenFormulatingAndRevisingStandards = .established ∧
        f.maximizesFoodWastePreventionOnPremiseOfEnsuringFoodSafety = .established) := by
  unfold art16Standards
  simp only [FactStatus.and_eq_established_iff]

theorem art16_standards_negated_iff (f : Art16StandardsFacts) :
    art16Standards.expected f = .negated ↔
      (f.considersAntiFoodWasteAsImportantFactorWhenFormulatingAndRevisingStandards = .negated ∨
        f.maximizesFoodWastePreventionOnPremiseOfEnsuringFoodSafety = .negated) := by
  unfold art16Standards
  simp only [FactStatus.and_eq_negated_iff]

theorem art16_standards_edges :
    art16Standards.expected ⟨.established, .established⟩ = .established ∧
    art16Standards.expected ⟨.negated, .established⟩ = .negated ∧
    art16Standards.expected ⟨.established, .negated⟩ = .negated ∧
    art16Standards.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art16ShelfLifeFacts where
  foodShelfLifeSetScientificallyAndReasonably : FactStatus
  shelfLifeProminentlyMarkedAndEasilyIdentifiable : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16ShelfLife :
    LegalModel (Art16ShelfLifeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 16 "2"
       "食品保质期应当科学合理设置，显著标注，容易辨识。"
     methods := [.literal]
     conclusion := "保质期科学合理设置 ∧ 显著标注容易辨识 两项均成立 → 第16条第2款要求成立。"
     scopeNote := "只核第16条第2款食品保质期设置与标注：具体认定由外部事实或有权解释核定。"
     externalFacts := ["食品保质期是否科学合理设置", "保质期是否显著标注、容易辨识"] },
   fun f =>
     f.foodShelfLifeSetScientificallyAndReasonably.and
       f.shelfLifeProminentlyMarkedAndEasilyIdentifiable⟩

theorem art16_shelf_life_iff (f : Art16ShelfLifeFacts) :
    art16ShelfLife.expected f = .established ↔
      (f.foodShelfLifeSetScientificallyAndReasonably = .established ∧
        f.shelfLifeProminentlyMarkedAndEasilyIdentifiable = .established) := by
  unfold art16ShelfLife
  simp only [FactStatus.and_eq_established_iff]

theorem art16_shelf_life_negated_iff (f : Art16ShelfLifeFacts) :
    art16ShelfLife.expected f = .negated ↔
      (f.foodShelfLifeSetScientificallyAndReasonably = .negated ∨
        f.shelfLifeProminentlyMarkedAndEasilyIdentifiable = .negated) := by
  unfold art16ShelfLife
  simp only [FactStatus.and_eq_negated_iff]

theorem art16_shelf_life_edges :
    art16ShelfLife.expected ⟨.established, .established⟩ = .established ∧
    art16ShelfLife.expected ⟨.negated, .established⟩ = .negated ∧
    art16ShelfLife.expected ⟨.established, .negated⟩ = .negated ∧
    art16ShelfLife.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art7Measures.reading.source.provision.article.base, art7Measures.reading.source.provision.paragraph),
     (art7NoInducement.reading.source.provision.article.base, art7NoInducement.reading.source.provision.paragraph),
     (art7MenuInfo.reading.source.provision.article.base, art7MenuInfo.reading.source.provision.paragraph),
     (art7RewardCharge.reading.source.provision.article.base, art7RewardCharge.reading.source.provision.paragraph),
     (art7Digital.reading.source.provision.article.base, art7Digital.reading.source.provision.paragraph),
     (art9School.reading.source.provision.article.base, art9School.reading.source.provision.paragraph),
     (art9Canteen.reading.source.provision.article.base, art9Canteen.reading.source.provision.paragraph),
     (art11Tourism.reading.source.provision.article.base, art11Tourism.reading.source.provision.paragraph),
     (art12Retail.reading.source.provision.article.base, art12Retail.reading.source.provision.paragraph),
     (art13Governments.reading.source.provision.article.base, art13Governments.reading.source.provision.paragraph),
     (art13Dining.reading.source.provision.article.base, art13Dining.reading.source.provision.paragraph),
     (art14Individual.reading.source.provision.article.base, art14Individual.reading.source.provision.paragraph),
     (art14Family.reading.source.provision.article.base, art14Family.reading.source.provision.paragraph),
     (art15State.reading.source.provision.article.base, art15State.reading.source.provision.paragraph),
     (art15Operator.reading.source.provision.article.base, art15Operator.reading.source.provision.paragraph),
     (art16Standards.reading.source.provision.article.base, art16Standards.reading.source.provision.paragraph),
     (art16ShelfLife.reading.source.provision.article.base, art16ShelfLife.reading.source.provision.paragraph)] =
      [(7, "1"), (7, "2"), (7, "3"), (7, "4"), (7, "5"), (9, "1"), (9, "2"), (11, "1"),
       (12, "1"), (13, "1"), (13, "2"), (14, "1"), (14, "2"), (15, "1"), (15, "2"), (16, "1"), (16, "2")] := rfl

end CnLaw.Semantics.FoodWaste.PreventionMeasures
