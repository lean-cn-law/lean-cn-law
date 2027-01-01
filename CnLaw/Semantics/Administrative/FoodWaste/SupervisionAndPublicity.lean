import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反食品浪费法》第十七条至第二十一条、第二十三条：监督检查、社会共治与宣传教育

现行《中华人民共和国反食品浪费法》（`cn_04_074`，2021-04-29 通过并施行）本批次覆盖：
- 第十七条：各级政府监督检查机制及对严重浪费食品经营者的约谈与立即整改；
- 第十八条：机关事务管理部门建立机关食堂反食品浪费评估通报制度并纳入公共机构节能考核和节约型机关创建；
- 第十九条：食品餐饮行业协会自律、团体标准、宣传监测公布及消费者协会教育；
- 第二十条：机关团体事业单位基层群众性自治组织文明创建、宣传教育与光盘行动；县级以上政府持续宣传教育及全国粮食安全宣传周；
- 第二十一条：教育行政部门指导督促学校教育管理，学校国情教育、教学融入、专题活动、习惯培养、监督检查与奖惩措施；
- 第二十三条：县级以上民政、市场监管部门建立捐赠需求对接机制、引导捐赠与接收分发；国家鼓励社会力量参与，网络信息服务平台搭建。

本模块不认定立法缺陷；监督检查、约谈整改、评估通报、自律监测及捐赠活动的具体情况，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.FoodWaste.SupervisionAndPublicity

open CnLaw CnLaw.Organization

@[legal_model] structure Art17MechanismFacts where
  establishesSupervisionAndInspectionMechanism : FactStatus
  promptlyUrgesRectificationOfFoodWasteProblemsFound : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17Mechanism :
    LegalModel (Art17MechanismFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 17 "1"
       "各级人民政府及其有关部门应当建立反食品浪费监督检查机制，对发现的食品浪费问题及时督促整改。"
     methods := [.literal]
     conclusion := "建立监督检查机制 ∧ 对发现食品浪费问题及时督促整改 两项均成立 → 第17条第1款要求成立。"
     scopeNote := "只核第17条第1款监督检查机制与督促整改：机制建立、问题发现及督促整改的认定由外部事实或有权解释核定。"
     externalFacts := ["是否建立反食品浪费监督检查机制", "对发现的食品浪费问题是否及时督促整改"] },
   fun f =>
     f.establishesSupervisionAndInspectionMechanism.and
       f.promptlyUrgesRectificationOfFoodWasteProblemsFound⟩

theorem art17_mechanism_iff (f : Art17MechanismFacts) :
    art17Mechanism.expected f = .established ↔
      (f.establishesSupervisionAndInspectionMechanism = .established ∧
        f.promptlyUrgesRectificationOfFoodWasteProblemsFound = .established) := by
  unfold art17Mechanism
  simp only [FactStatus.and_eq_established_iff]

theorem art17_mechanism_negated_iff (f : Art17MechanismFacts) :
    art17Mechanism.expected f = .negated ↔
      (f.establishesSupervisionAndInspectionMechanism = .negated ∨
        f.promptlyUrgesRectificationOfFoodWasteProblemsFound = .negated) := by
  unfold art17Mechanism
  simp only [FactStatus.and_eq_negated_iff]

theorem art17_mechanism_edges :
    art17Mechanism.expected ⟨.established, .established⟩ = .established ∧
    art17Mechanism.expected ⟨.negated, .established⟩ = .negated ∧
    art17Mechanism.expected ⟨.established, .negated⟩ = .negated ∧
    art17Mechanism.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art17TalkFacts where
  seriouslyWastesFoodInFoodProductionAndOperation : FactStatus
  mayConductRegulatoryTalkWithLegalRepresentativeOrMainResponsiblePerson : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17Talk :
    LegalModel (Art17TalkFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 17 "2"
       "食品生产经营者在食品生产经营过程中严重浪费食品的，县级以上地方人民政府市场监督管理、商务等部门可以对其法定代表人或者主要负责人进行约谈。被约谈的食品生产经营者应当立即整改。"
     methods := [.literal]
     conclusion := "食品生产经营过程中严重浪费食品的，可以对其法定代表人或主要负责人约谈；情形不成立视为未触发。"
     scopeNote := "只核第17条第2款严重浪费时的约谈：“可以”为授权性规范；严重浪费、约谈对象及部门的认定由外部事实或有权解释核定。"
     externalFacts := ["食品生产经营过程中是否严重浪费食品", "是否可以对其法定代表人或者主要负责人进行约谈"] },
   fun f =>
     f.seriouslyWastesFoodInFoodProductionAndOperation.not.or
       f.mayConductRegulatoryTalkWithLegalRepresentativeOrMainResponsiblePerson⟩

theorem art17_talk_iff (f : Art17TalkFacts) :
    art17Talk.expected f = .established ↔
      (f.seriouslyWastesFoodInFoodProductionAndOperation = .negated ∨
        f.mayConductRegulatoryTalkWithLegalRepresentativeOrMainResponsiblePerson = .established) := by
  unfold art17Talk
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art17_talk_negated_iff (f : Art17TalkFacts) :
    art17Talk.expected f = .negated ↔
      (f.seriouslyWastesFoodInFoodProductionAndOperation = .established ∧
        f.mayConductRegulatoryTalkWithLegalRepresentativeOrMainResponsiblePerson = .negated) := by
  unfold art17Talk
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art17_talk_edges :
    art17Talk.expected ⟨.negated, .negated⟩ = .established ∧
    art17Talk.expected ⟨.established, .established⟩ = .established ∧
    art17Talk.expected ⟨.established, .negated⟩ = .negated ∧
    art17Talk.expected ⟨.undetermined, .established⟩ = .established ∧
    art17Talk.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art17RectifyFacts where
  wasConductedRegulatoryTalk : FactStatus
  immediatelyRectifies : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17Rectify :
    LegalModel (Art17RectifyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 17 "2"
       "食品生产经营者在食品生产经营过程中严重浪费食品的，县级以上地方人民政府市场监督管理、商务等部门可以对其法定代表人或者主要负责人进行约谈。被约谈的食品生产经营者应当立即整改。"
     methods := [.literal]
     conclusion := "被约谈的食品生产经营者应当立即整改；未被约谈视为未触发。"
     scopeNote := "只核第17条第2款被约谈后立即整改义务：约谈事实及立即整改的认定由外部事实或有权解释核定；未被约谈不触发。"
     externalFacts := ["食品生产经营者是否被约谈", "被约谈后是否立即整改"] },
   fun f =>
     f.wasConductedRegulatoryTalk.not.or
       f.immediatelyRectifies⟩

theorem art17_rectify_iff (f : Art17RectifyFacts) :
    art17Rectify.expected f = .established ↔
      (f.wasConductedRegulatoryTalk = .negated ∨ f.immediatelyRectifies = .established) := by
  unfold art17Rectify
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art17_rectify_negated_iff (f : Art17RectifyFacts) :
    art17Rectify.expected f = .negated ↔
      (f.wasConductedRegulatoryTalk = .established ∧ f.immediatelyRectifies = .negated) := by
  unfold art17Rectify
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art17_rectify_edges :
    art17Rectify.expected ⟨.negated, .negated⟩ = .established ∧
    art17Rectify.expected ⟨.established, .established⟩ = .established ∧
    art17Rectify.expected ⟨.established, .negated⟩ = .negated ∧
    art17Rectify.expected ⟨.undetermined, .established⟩ = .established ∧
    art17Rectify.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art18Facts where
  establishesEvaluationAndNotificationSystemForOrganCanteenAntiFoodWaste : FactStatus
  includesAntiFoodWasteInEnergyAndResourceConservationAssessmentOfPublicInstitutions : FactStatus
  includesAntiFoodWasteInEconomicalOrganCreationActivities : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18 :
    LegalModel (Art18Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 18 "1"
       "机关事务管理部门会同有关部门建立机关食堂反食品浪费工作成效评估和通报制度，将反食品浪费纳入公共机构节约能源资源考核和节约型机关创建活动内容。"
     methods := [.literal]
     conclusion := "第18条三项要求全部成立的，第18条要求成立；任一项不成立的不成立。"
     scopeNote := "只核第18条机关食堂评估通报与纳入公共机构考核、节约型机关创建：具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否建立机关食堂反食品浪费工作成效评估和通报制度", "是否将反食品浪费纳入公共机构节约能源资源考核", "是否纳入节约型机关创建活动内容"] },
   fun f =>
     (f.establishesEvaluationAndNotificationSystemForOrganCanteenAntiFoodWaste.and
        f.includesAntiFoodWasteInEnergyAndResourceConservationAssessmentOfPublicInstitutions).and
        f.includesAntiFoodWasteInEconomicalOrganCreationActivities⟩

theorem art18_iff (f : Art18Facts) :
    art18.expected f = .established ↔
      (f.establishesEvaluationAndNotificationSystemForOrganCanteenAntiFoodWaste = .established ∧
        f.includesAntiFoodWasteInEnergyAndResourceConservationAssessmentOfPublicInstitutions = .established ∧
        f.includesAntiFoodWasteInEconomicalOrganCreationActivities = .established) := by
  unfold art18
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art18_negated_iff (f : Art18Facts) :
    art18.expected f = .negated ↔
      (f.establishesEvaluationAndNotificationSystemForOrganCanteenAntiFoodWaste = .negated ∨
        f.includesAntiFoodWasteInEnergyAndResourceConservationAssessmentOfPublicInstitutions = .negated ∨
        f.includesAntiFoodWasteInEconomicalOrganCreationActivities = .negated) := by
  unfold art18
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art18_edges :
    art18.expected ⟨.established, .established, .established⟩ = .established ∧
    art18.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art18.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art18.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art18.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art19SelfDisciplineFacts where
  strengthensIndustrySelfDiscipline : FactStatus
  formulatesAndImplementsAntiFoodWasteGroupStandardsAndSelfDisciplineNorms : FactStatus
  publicizesAndPopularizesFoodWastePreventionKnowledgeAndPromotesAdvancedModels : FactStatus
  guidesMembersToConsciouslyCarryOutAntiFoodWasteAndMeasuresForWastefulMembers : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19SelfDiscipline :
    LegalModel (Art19SelfDisciplineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 19 "1"
       "食品、餐饮行业协会等应当加强行业自律，依法制定、实施反食品浪费等相关团体标准和行业自律规范，宣传、普及防止食品浪费知识，推广先进典型，引导会员自觉开展反食品浪费活动，对有浪费行为的会员采取必要的自律措施。"
     methods := [.literal]
     conclusion := "第19条第1款四项要求全部成立的，第1款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第19条第1款行业协会自律、团体标准、宣传推广与引导会员自律：具体认定由外部事实或有权解释核定；“食品、餐饮行业协会等”为不穷尽列举。"
     externalFacts := ["是否加强行业自律", "是否依法制定、实施反食品浪费等相关团体标准和行业自律规范", "是否宣传、普及防止食品浪费知识并推广先进典型", "是否引导会员自觉开展反食品浪费活动并对浪费会员采取必要自律措施"] },
   fun f =>
     (f.strengthensIndustrySelfDiscipline.and
        f.formulatesAndImplementsAntiFoodWasteGroupStandardsAndSelfDisciplineNorms).and
        (f.publicizesAndPopularizesFoodWastePreventionKnowledgeAndPromotesAdvancedModels.and
          f.guidesMembersToConsciouslyCarryOutAntiFoodWasteAndMeasuresForWastefulMembers)⟩

theorem art19_self_discipline_iff (f : Art19SelfDisciplineFacts) :
    art19SelfDiscipline.expected f = .established ↔
      (f.strengthensIndustrySelfDiscipline = .established ∧
        f.formulatesAndImplementsAntiFoodWasteGroupStandardsAndSelfDisciplineNorms = .established ∧
        f.publicizesAndPopularizesFoodWastePreventionKnowledgeAndPromotesAdvancedModels = .established ∧
        f.guidesMembersToConsciouslyCarryOutAntiFoodWasteAndMeasuresForWastefulMembers = .established) := by
  unfold art19SelfDiscipline
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art19_self_discipline_negated_iff (f : Art19SelfDisciplineFacts) :
    art19SelfDiscipline.expected f = .negated ↔
      (f.strengthensIndustrySelfDiscipline = .negated ∨
        f.formulatesAndImplementsAntiFoodWasteGroupStandardsAndSelfDisciplineNorms = .negated ∨
        f.publicizesAndPopularizesFoodWastePreventionKnowledgeAndPromotesAdvancedModels = .negated ∨
        f.guidesMembersToConsciouslyCarryOutAntiFoodWasteAndMeasuresForWastefulMembers = .negated) := by
  unfold art19SelfDiscipline
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art19_self_discipline_edges :
    art19SelfDiscipline.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art19SelfDiscipline.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art19SelfDiscipline.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art19SelfDiscipline.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art19SelfDiscipline.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art19SelfDiscipline.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art19MonitoringFacts where
  conductsFoodWasteMonitoringAndStrengthensAnalysisAndEvaluation : FactStatus
  annuallyDisclosesAntiFoodWasteSituationAndMonitoringResultsToSociety : FactStatus
  providesSupportForStateOrgansLawsRegulationsPoliciesStandardsAndResearchAndAcceptsSocialSupervision : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19Monitoring :
    LegalModel (Art19MonitoringFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 19 "2"
       "食品、餐饮行业协会等应当开展食品浪费监测，加强分析评估，每年向社会公布有关反食品浪费情况及监测评估结果，为国家机关制定法律、法规、政策、标准和开展有关问题研究提供支持，接受社会监督。"
     methods := [.literal]
     conclusion := "第19条第2款三项要求全部成立的，第2款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第19条第2款行业协会监测分析评估、年度公布及支持国家机关研究接受监督：具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否开展食品浪费监测并加强分析评估", "是否每年向社会公布反食品浪费情况及监测评估结果", "是否为制定法律法规政策标准和有关研究提供支持并接受社会监督"] },
   fun f =>
     (f.conductsFoodWasteMonitoringAndStrengthensAnalysisAndEvaluation.and
        f.annuallyDisclosesAntiFoodWasteSituationAndMonitoringResultsToSociety).and
        f.providesSupportForStateOrgansLawsRegulationsPoliciesStandardsAndResearchAndAcceptsSocialSupervision⟩

theorem art19_monitoring_iff (f : Art19MonitoringFacts) :
    art19Monitoring.expected f = .established ↔
      (f.conductsFoodWasteMonitoringAndStrengthensAnalysisAndEvaluation = .established ∧
        f.annuallyDisclosesAntiFoodWasteSituationAndMonitoringResultsToSociety = .established ∧
        f.providesSupportForStateOrgansLawsRegulationsPoliciesStandardsAndResearchAndAcceptsSocialSupervision = .established) := by
  unfold art19Monitoring
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art19_monitoring_negated_iff (f : Art19MonitoringFacts) :
    art19Monitoring.expected f = .negated ↔
      (f.conductsFoodWasteMonitoringAndStrengthensAnalysisAndEvaluation = .negated ∨
        f.annuallyDisclosesAntiFoodWasteSituationAndMonitoringResultsToSociety = .negated ∨
        f.providesSupportForStateOrgansLawsRegulationsPoliciesStandardsAndResearchAndAcceptsSocialSupervision = .negated) := by
  unfold art19Monitoring
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art19_monitoring_edges :
    art19Monitoring.expected ⟨.established, .established, .established⟩ = .established ∧
    art19Monitoring.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art19Monitoring.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art19Monitoring.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art19Monitoring.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art19ConsumerFacts where
  consumerAssociationsStrengthenConsumerDietaryConsumptionEducation : FactStatus
  guidesFormationOfConsumptionHabitsConsciouslyResistingWaste : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19Consumer :
    LegalModel (Art19ConsumerFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 19 "3"
       "消费者协会和其他消费者组织应当对消费者加强饮食消费教育，引导形成自觉抵制浪费的消费习惯。"
     methods := [.literal]
     conclusion := "加强饮食消费教育 ∧ 引导形成自觉抵制浪费消费习惯 两项均成立 → 第19条第3款要求成立。"
     scopeNote := "只核第19条第3款消费者协会等饮食消费教育与习惯引导：具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否对消费者加强饮食消费教育", "是否引导形成自觉抵制浪费的消费习惯"] },
   fun f =>
     f.consumerAssociationsStrengthenConsumerDietaryConsumptionEducation.and
       f.guidesFormationOfConsumptionHabitsConsciouslyResistingWaste⟩

theorem art19_consumer_iff (f : Art19ConsumerFacts) :
    art19Consumer.expected f = .established ↔
      (f.consumerAssociationsStrengthenConsumerDietaryConsumptionEducation = .established ∧
        f.guidesFormationOfConsumptionHabitsConsciouslyResistingWaste = .established) := by
  unfold art19Consumer
  simp only [FactStatus.and_eq_established_iff]

theorem art19_consumer_negated_iff (f : Art19ConsumerFacts) :
    art19Consumer.expected f = .negated ↔
      (f.consumerAssociationsStrengthenConsumerDietaryConsumptionEducation = .negated ∨
        f.guidesFormationOfConsumptionHabitsConsciouslyResistingWaste = .negated) := by
  unfold art19Consumer
  simp only [FactStatus.and_eq_negated_iff]

theorem art19_consumer_edges :
    art19Consumer.expected ⟨.established, .established⟩ = .established ∧
    art19Consumer.expected ⟨.negated, .established⟩ = .negated ∧
    art19Consumer.expected ⟨.established, .negated⟩ = .negated ∧
    art19Consumer.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art20UnitsFacts where
  includesStrictEconomyAndOpposingWasteAsContentOfSpiritualCivilizationCreationActivities : FactStatus
  incorporatesAntiFoodWasteIntoCreationEvaluationSystemsCitizenConventionsAndIndustryNorms : FactStatus
  strengthensAntiFoodWastePublicityEducationAndScientificPopularization : FactStatus
  promotesCleanPlateAction : FactStatus
  advocatesCivilizedHealthyScientificDietaryCultureAndEnhancesPublicAwareness : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art20Units :
    LegalModel (Art20UnitsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 20 "1"
       "机关、人民团体、社会组织、企业事业单位和基层群众性自治组织应当将厉行节约、反对浪费作为群众性精神文明创建活动内容，纳入相关创建测评体系和各地市民公约、村规民约、行业规范等，加强反食品浪费宣传教育和科学普及，推动开展“光盘行动”，倡导文明、健康、科学的饮食文化，增强公众反食品浪费意识。"
     methods := [.literal]
     conclusion := "第20条第1款五项要求全部成立的，第1款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第20条第1款机关团体社会组织企事业单位基层自治组织五项要求：文明创建、测评体系公约规范纳入、宣传教育科普、光盘行动及饮食文化倡导的认定由外部事实或有权解释核定；“等”为不穷尽列举。"
     externalFacts := ["是否将厉行节约、反对浪费作为群众性精神文明创建活动内容", "是否纳入相关创建测评体系和市民公约、村规民约、行业规范等", "是否加强反食品浪费宣传教育和科学普及", "是否推动开展光盘行动", "是否倡导文明、健康、科学的饮食文化并增强公众反食品浪费意识"] },
   fun f =>
     (((f.includesStrictEconomyAndOpposingWasteAsContentOfSpiritualCivilizationCreationActivities.and
        f.incorporatesAntiFoodWasteIntoCreationEvaluationSystemsCitizenConventionsAndIndustryNorms).and
        (f.strengthensAntiFoodWastePublicityEducationAndScientificPopularization.and
          f.promotesCleanPlateAction)).and
        f.advocatesCivilizedHealthyScientificDietaryCultureAndEnhancesPublicAwareness)⟩

theorem art20_units_iff (f : Art20UnitsFacts) :
    art20Units.expected f = .established ↔
      (f.includesStrictEconomyAndOpposingWasteAsContentOfSpiritualCivilizationCreationActivities = .established ∧
        f.incorporatesAntiFoodWasteIntoCreationEvaluationSystemsCitizenConventionsAndIndustryNorms = .established ∧
        f.strengthensAntiFoodWastePublicityEducationAndScientificPopularization = .established ∧
        f.promotesCleanPlateAction = .established ∧
        f.advocatesCivilizedHealthyScientificDietaryCultureAndEnhancesPublicAwareness = .established) := by
  unfold art20Units
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art20_units_negated_iff (f : Art20UnitsFacts) :
    art20Units.expected f = .negated ↔
      (f.includesStrictEconomyAndOpposingWasteAsContentOfSpiritualCivilizationCreationActivities = .negated ∨
        f.incorporatesAntiFoodWasteIntoCreationEvaluationSystemsCitizenConventionsAndIndustryNorms = .negated ∨
        f.strengthensAntiFoodWastePublicityEducationAndScientificPopularization = .negated ∨
        f.promotesCleanPlateAction = .negated ∨
        f.advocatesCivilizedHealthyScientificDietaryCultureAndEnhancesPublicAwareness = .negated) := by
  unfold art20Units
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art20_units_edges :
    art20Units.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art20Units.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art20Units.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art20Units.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art20Units.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art20Units.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art20Units.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art20GovernmentsFacts where
  countyLevelAndAboveGovernmentsPersistentlyOrganizeAntiFoodWastePublicityEducation : FactStatus
  includesAntiFoodWasteAsImportantContentOfNationalFoodSecurityPublicityWeek : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art20Governments :
    LegalModel (Art20GovernmentsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 20 "2"
       "县级以上人民政府及其有关部门应当持续组织开展反食品浪费宣传教育，并将反食品浪费作为全国粮食安全宣传周的重要内容。"
     methods := [.literal]
     conclusion := "持续组织反食品浪费宣传教育 ∧ 将反食品浪费作为全国粮食安全宣传周重要内容 两项均成立 → 第20条第2款要求成立。"
     scopeNote := "只核第20条第2款县级以上政府持续宣传教育及全国粮食安全宣传周：具体认定由外部事实或有权解释核定。"
     externalFacts := ["县级以上人民政府及其有关部门是否持续组织开展反食品浪费宣传教育", "是否将反食品浪费作为全国粮食安全宣传周的重要内容"] },
   fun f =>
     f.countyLevelAndAboveGovernmentsPersistentlyOrganizeAntiFoodWastePublicityEducation.and
       f.includesAntiFoodWasteAsImportantContentOfNationalFoodSecurityPublicityWeek⟩

theorem art20_governments_iff (f : Art20GovernmentsFacts) :
    art20Governments.expected f = .established ↔
      (f.countyLevelAndAboveGovernmentsPersistentlyOrganizeAntiFoodWastePublicityEducation = .established ∧
        f.includesAntiFoodWasteAsImportantContentOfNationalFoodSecurityPublicityWeek = .established) := by
  unfold art20Governments
  simp only [FactStatus.and_eq_established_iff]

theorem art20_governments_negated_iff (f : Art20GovernmentsFacts) :
    art20Governments.expected f = .negated ↔
      (f.countyLevelAndAboveGovernmentsPersistentlyOrganizeAntiFoodWastePublicityEducation = .negated ∨
        f.includesAntiFoodWasteAsImportantContentOfNationalFoodSecurityPublicityWeek = .negated) := by
  unfold art20Governments
  simp only [FactStatus.and_eq_negated_iff]

theorem art20_governments_edges :
    art20Governments.expected ⟨.established, .established⟩ = .established ∧
    art20Governments.expected ⟨.negated, .established⟩ = .negated ∧
    art20Governments.expected ⟨.established, .negated⟩ = .negated ∧
    art20Governments.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art21EducationFacts where
  guidesSchoolsToStrengthenAntiFoodWasteEducationAndManagement : FactStatus
  urgesSchoolsToStrengthenAntiFoodWasteEducationAndManagement : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21Education :
    LegalModel (Art21EducationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 21 "1"
       "教育行政部门应当指导、督促学校加强反食品浪费教育和管理。"
     methods := [.literal]
     conclusion := "指导学校加强教育和管理 ∧ 督促学校加强教育和管理 两项均成立 → 第21条第1款要求成立。"
     scopeNote := "只核第21条第1款教育行政部门指导督促学校加强教育和管理：具体认定由外部事实或有权解释核定。"
     externalFacts := ["教育行政部门是否指导学校加强反食品浪费教育和管理", "教育行政部门是否督促学校加强反食品浪费教育和管理"] },
   fun f =>
     f.guidesSchoolsToStrengthenAntiFoodWasteEducationAndManagement.and
       f.urgesSchoolsToStrengthenAntiFoodWasteEducationAndManagement⟩

theorem art21_education_iff (f : Art21EducationFacts) :
    art21Education.expected f = .established ↔
      (f.guidesSchoolsToStrengthenAntiFoodWasteEducationAndManagement = .established ∧
        f.urgesSchoolsToStrengthenAntiFoodWasteEducationAndManagement = .established) := by
  unfold art21Education
  simp only [FactStatus.and_eq_established_iff]

theorem art21_education_negated_iff (f : Art21EducationFacts) :
    art21Education.expected f = .negated ↔
      (f.guidesSchoolsToStrengthenAntiFoodWasteEducationAndManagement = .negated ∨
        f.urgesSchoolsToStrengthenAntiFoodWasteEducationAndManagement = .negated) := by
  unfold art21Education
  simp only [FactStatus.and_eq_negated_iff]

theorem art21_education_edges :
    art21Education.expected ⟨.established, .established⟩ = .established ∧
    art21Education.expected ⟨.negated, .established⟩ = .negated ∧
    art21Education.expected ⟨.established, .negated⟩ = .negated ∧
    art21Education.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art21SchoolContentFacts where
  carriesOutNationalConditionsEducationAccordingToRegulations : FactStatus
  incorporatesStrictEconomyAndOpposingWasteIntoEducationAndTeachingContent : FactStatus
  carriesOutAntiFoodWasteSpecialEducationActivitiesThroughStudyPracticeLaborEtc : FactStatus
  cultivatesStudentsHabitsOfDiligenceFrugalityAndCherishingFood : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21SchoolContent :
    LegalModel (Art21SchoolContentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 21 "2"
       "学校应当按照规定开展国情教育，将厉行节约、反对浪费纳入教育教学内容，通过学习实践、体验劳动等形式，开展反食品浪费专题教育活动，培养学生形成勤俭节约、珍惜粮食的习惯。"
     methods := [.literal]
     conclusion := "第21条第2款四项任务全部成立的，第2款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第21条第2款学校国情教育、教学内容融入、专题活动及习惯培养：具体认定由外部事实或有权解释核定；“等”为不穷尽列举。"
     externalFacts := ["学校是否按照规定开展国情教育", "是否将厉行节约、反对浪费纳入教育教学内容", "是否通过多种形式开展反食品浪费专题教育活动", "是否培养学生形成勤俭节约、珍惜粮食的习惯"] },
   fun f =>
     (f.carriesOutNationalConditionsEducationAccordingToRegulations.and
        f.incorporatesStrictEconomyAndOpposingWasteIntoEducationAndTeachingContent).and
        (f.carriesOutAntiFoodWasteSpecialEducationActivitiesThroughStudyPracticeLaborEtc.and
          f.cultivatesStudentsHabitsOfDiligenceFrugalityAndCherishingFood)⟩

theorem art21_school_content_iff (f : Art21SchoolContentFacts) :
    art21SchoolContent.expected f = .established ↔
      (f.carriesOutNationalConditionsEducationAccordingToRegulations = .established ∧
        f.incorporatesStrictEconomyAndOpposingWasteIntoEducationAndTeachingContent = .established ∧
        f.carriesOutAntiFoodWasteSpecialEducationActivitiesThroughStudyPracticeLaborEtc = .established ∧
        f.cultivatesStudentsHabitsOfDiligenceFrugalityAndCherishingFood = .established) := by
  unfold art21SchoolContent
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art21_school_content_negated_iff (f : Art21SchoolContentFacts) :
    art21SchoolContent.expected f = .negated ↔
      (f.carriesOutNationalConditionsEducationAccordingToRegulations = .negated ∨
        f.incorporatesStrictEconomyAndOpposingWasteIntoEducationAndTeachingContent = .negated ∨
        f.carriesOutAntiFoodWasteSpecialEducationActivitiesThroughStudyPracticeLaborEtc = .negated ∨
        f.cultivatesStudentsHabitsOfDiligenceFrugalityAndCherishingFood = .negated) := by
  unfold art21SchoolContent
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art21_school_content_edges :
    art21SchoolContent.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art21SchoolContent.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art21SchoolContent.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art21SchoolContent.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art21SchoolContent.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art21SchoolContent.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art21SchoolMechanismFacts where
  establishesSupervisionAndInspectionMechanismForPreventingFoodWaste : FactStatus
  formulatesAndImplementsCorrespondingRewardAndPunishmentMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21SchoolMechanism :
    LegalModel (Art21SchoolMechanismFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 21 "3"
       "学校应当建立防止食品浪费的监督检查机制，制定、实施相应的奖惩措施。"
     methods := [.literal]
     conclusion := "建立监督检查机制 ∧ 制定实施相应奖惩措施 两项均成立 → 第21条第3款要求成立。"
     scopeNote := "只核第21条第3款学校监督检查机制与奖惩措施：具体认定由外部事实或有权解释核定。"
     externalFacts := ["学校是否建立防止食品浪费的监督检查机制", "是否制定、实施相应的奖惩措施"] },
   fun f =>
     f.establishesSupervisionAndInspectionMechanismForPreventingFoodWaste.and
       f.formulatesAndImplementsCorrespondingRewardAndPunishmentMeasures⟩

theorem art21_school_mechanism_iff (f : Art21SchoolMechanismFacts) :
    art21SchoolMechanism.expected f = .established ↔
      (f.establishesSupervisionAndInspectionMechanismForPreventingFoodWaste = .established ∧
        f.formulatesAndImplementsCorrespondingRewardAndPunishmentMeasures = .established) := by
  unfold art21SchoolMechanism
  simp only [FactStatus.and_eq_established_iff]

theorem art21_school_mechanism_negated_iff (f : Art21SchoolMechanismFacts) :
    art21SchoolMechanism.expected f = .negated ↔
      (f.establishesSupervisionAndInspectionMechanismForPreventingFoodWaste = .negated ∨
        f.formulatesAndImplementsCorrespondingRewardAndPunishmentMeasures = .negated) := by
  unfold art21SchoolMechanism
  simp only [FactStatus.and_eq_negated_iff]

theorem art21_school_mechanism_edges :
    art21SchoolMechanism.expected ⟨.established, .established⟩ = .established ∧
    art21SchoolMechanism.expected ⟨.negated, .established⟩ = .negated ∧
    art21SchoolMechanism.expected ⟨.established, .negated⟩ = .negated ∧
    art21SchoolMechanism.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art23DonationFacts where
  establishesDonationDemandMatchingMechanism : FactStatus
  guidesFoodOperatorsEtcToDonateFoodUnderFoodSafetyPremise : FactStatus
  relevantOrganizationsReceiveAndDistributeFoodTimelyAccordingToNeeds : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art23Donation :
    LegalModel (Art23DonationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 23 "1"
       "县级以上地方人民政府民政、市场监督管理部门等建立捐赠需求对接机制，引导食品生产经营者等在保证食品安全的前提下向有关社会组织、福利机构、救助机构等组织或者个人捐赠食品。有关组织根据需要，及时接收、分发食品。"
     methods := [.literal]
     conclusion := "第23条第1款三项任务全部成立的，第1款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第23条第1款捐赠需求对接、引导捐赠与接收分发：具体认定由外部事实或有权解释核定；相关组织和对象为不穷尽列举。"
     externalFacts := ["是否建立捐赠需求对接机制", "是否引导食品生产经营者等在保证食品安全的前提下捐赠食品", "有关组织是否根据需要及时接收、分发食品"] },
   fun f =>
     (f.establishesDonationDemandMatchingMechanism.and
        f.guidesFoodOperatorsEtcToDonateFoodUnderFoodSafetyPremise).and
        f.relevantOrganizationsReceiveAndDistributeFoodTimelyAccordingToNeeds⟩

theorem art23_donation_iff (f : Art23DonationFacts) :
    art23Donation.expected f = .established ↔
      (f.establishesDonationDemandMatchingMechanism = .established ∧
        f.guidesFoodOperatorsEtcToDonateFoodUnderFoodSafetyPremise = .established ∧
        f.relevantOrganizationsReceiveAndDistributeFoodTimelyAccordingToNeeds = .established) := by
  unfold art23Donation
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art23_donation_negated_iff (f : Art23DonationFacts) :
    art23Donation.expected f = .negated ↔
      (f.establishesDonationDemandMatchingMechanism = .negated ∨
        f.guidesFoodOperatorsEtcToDonateFoodUnderFoodSafetyPremise = .negated ∨
        f.relevantOrganizationsReceiveAndDistributeFoodTimelyAccordingToNeeds = .negated) := by
  unfold art23Donation
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art23_donation_edges :
    art23Donation.expected ⟨.established, .established, .established⟩ = .established ∧
    art23Donation.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art23Donation.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art23Donation.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art23Donation.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art23EncouragementFacts where
  stateEncouragesSocialForcesToParticipateInFoodDonationActivities : FactStatus
  networkInformationServiceProvidersMayBuildPlatformsToProvideFoodDonationServices : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art23Encouragement :
    LegalModel (Art23EncouragementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ 23 "2"
       "国家鼓励社会力量参与食品捐赠活动。网络信息服务提供者可以搭建平台，为食品捐赠等提供服务。"
     methods := [.literal]
     conclusion := "鼓励社会力量参与捐赠 ∧ 网络信息服务平台搭建提供服务 两项均成立 → 第23条第2款要求成立。"
     scopeNote := "只核第23条第2款社会力量参与与网络平台服务：鼓励性规范和授权性规范，具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否鼓励社会力量参与食品捐赠活动", "网络信息服务提供者是否可以搭建平台为食品捐赠等提供服务"] },
   fun f =>
     f.stateEncouragesSocialForcesToParticipateInFoodDonationActivities.and
       f.networkInformationServiceProvidersMayBuildPlatformsToProvideFoodDonationServices⟩

theorem art23_encouragement_iff (f : Art23EncouragementFacts) :
    art23Encouragement.expected f = .established ↔
      (f.stateEncouragesSocialForcesToParticipateInFoodDonationActivities = .established ∧
        f.networkInformationServiceProvidersMayBuildPlatformsToProvideFoodDonationServices = .established) := by
  unfold art23Encouragement
  simp only [FactStatus.and_eq_established_iff]

theorem art23_encouragement_negated_iff (f : Art23EncouragementFacts) :
    art23Encouragement.expected f = .negated ↔
      (f.stateEncouragesSocialForcesToParticipateInFoodDonationActivities = .negated ∨
        f.networkInformationServiceProvidersMayBuildPlatformsToProvideFoodDonationServices = .negated) := by
  unfold art23Encouragement
  simp only [FactStatus.and_eq_negated_iff]

theorem art23_encouragement_edges :
    art23Encouragement.expected ⟨.established, .established⟩ = .established ∧
    art23Encouragement.expected ⟨.negated, .established⟩ = .negated ∧
    art23Encouragement.expected ⟨.established, .negated⟩ = .negated ∧
    art23Encouragement.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art17Mechanism.reading.source.provision.article.base, art17Mechanism.reading.source.provision.paragraph),
     (art17Talk.reading.source.provision.article.base, art17Talk.reading.source.provision.paragraph),
     (art17Rectify.reading.source.provision.article.base, art17Rectify.reading.source.provision.paragraph),
     (art18.reading.source.provision.article.base, art18.reading.source.provision.paragraph),
     (art19SelfDiscipline.reading.source.provision.article.base, art19SelfDiscipline.reading.source.provision.paragraph),
     (art19Monitoring.reading.source.provision.article.base, art19Monitoring.reading.source.provision.paragraph),
     (art19Consumer.reading.source.provision.article.base, art19Consumer.reading.source.provision.paragraph),
     (art20Units.reading.source.provision.article.base, art20Units.reading.source.provision.paragraph),
     (art20Governments.reading.source.provision.article.base, art20Governments.reading.source.provision.paragraph),
     (art21Education.reading.source.provision.article.base, art21Education.reading.source.provision.paragraph),
     (art21SchoolContent.reading.source.provision.article.base, art21SchoolContent.reading.source.provision.paragraph),
     (art21SchoolMechanism.reading.source.provision.article.base, art21SchoolMechanism.reading.source.provision.paragraph),
     (art23Donation.reading.source.provision.article.base, art23Donation.reading.source.provision.paragraph),
     (art23Encouragement.reading.source.provision.article.base, art23Encouragement.reading.source.provision.paragraph)] =
      [(17, "1"), (17, "2"), (17, "2"), (18, "1"), (19, "1"), (19, "2"), (19, "3"),
       (20, "1"), (20, "2"), (21, "1"), (21, "2"), (21, "3"), (23, "1"), (23, "2")] := rfl

end CnLaw.Semantics.FoodWaste.SupervisionAndPublicity
