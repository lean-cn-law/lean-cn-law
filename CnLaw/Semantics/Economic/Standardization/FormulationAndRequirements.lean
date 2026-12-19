import CnLaw.Kernel.LegalModel.Attributes

/-!
# 标准化法：标准制定程序义务、技术要求底线与民事责任

《中华人民共和国标准化法》（`cn_05_007`，2018-01-01 施行）第10条、第14条至第18条、
第21条第1款、第22条第2款、第25条、第28条、第36条、第38条的语义模型。
每个模型只覆盖条文的一个义务、禁止或责任结构，三态取值采用强 Kleene 逻辑，具体边界由定理逐格锁定。
-/

namespace CnLaw.Semantics.Economic.Standardization.FormulationAndRequirements

open CnLaw CnLaw.Organization

/-- 第10条第1款：属于应当制定强制性国家标准的技术要求时，制定强制性国家标准的义务成立与违反。 -/
@[legal_model] structure Art10MandatoryOutcome where
  /-- 制定强制性国家标准的义务成立。 -/
  dutyApplies : FactStatus
  /-- 对应当制定强制性国家标准的技术要求未制定强制性国家标准。 -/
  violated : FactStatus

@[legal_model] def art10MandatoryNational :
    LegalModel (FactStatus → FactStatus → Art10MandatoryOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_007", "2018-01-01", 10, "1"⟩,
       "对保障人身健康和生命财产安全、国家安全、生态环境安全以及满足经济社会管理基本需要的技术要求，应当制定强制性国家标准。"⟩
     methods := [.literal]
     conclusion := "技术要求属于保障人身健康和生命财产安全、国家安全、生态环境安全以及满足经济社会管理基本需要（`essentialTechnicalRequirement`）时，制定强制性国家标准的义务（`dutyApplies`）成立；义务成立而未制定强制性国家标准（`formulatedMandatoryStandard` 明确否定）时违反（`violated`）成立；义务成立而是否制定未定时未定，不推定为已制定。"
     scopeNote := "只核第10条第1款应当制定强制性国家标准的义务。技术要求是否属于保障人身健康和生命财产安全、国家安全、生态环境安全以及满足经济社会管理基本需要的范围作为外部事实提供；第10条第2款至第5款的立项审查、立项建议、批准发布以及法律、行政法规和国务院决定另有规定的从其规定，分别见相邻模型或不在本模型展开。"
     externalFacts := [
       "技术要求属于保障人身健康和生命财产安全、国家安全、生态环境安全以及满足经济社会管理基本需要的范围",
       "已制定强制性国家标准的事实"
     ] },
   fun essentialTechnicalRequirement formulatedMandatoryStandard =>
     { dutyApplies := essentialTechnicalRequirement
       violated := essentialTechnicalRequirement.and formulatedMandatoryStandard.not }⟩

theorem art10_duty_iff (essentialTechnicalRequirement formulatedMandatoryStandard : FactStatus) :
    (art10MandatoryNational.expected essentialTechnicalRequirement formulatedMandatoryStandard).dutyApplies = .established ↔
      essentialTechnicalRequirement = .established := by
  cases essentialTechnicalRequirement <;> cases formulatedMandatoryStandard <;> decide

theorem art10_duty_negated_iff (essentialTechnicalRequirement formulatedMandatoryStandard : FactStatus) :
    (art10MandatoryNational.expected essentialTechnicalRequirement formulatedMandatoryStandard).dutyApplies = .negated ↔
      essentialTechnicalRequirement = .negated := by
  cases essentialTechnicalRequirement <;> cases formulatedMandatoryStandard <;> decide

theorem art10_duty_undetermined_iff (essentialTechnicalRequirement formulatedMandatoryStandard : FactStatus) :
    (art10MandatoryNational.expected essentialTechnicalRequirement formulatedMandatoryStandard).dutyApplies = .undetermined ↔
      essentialTechnicalRequirement = .undetermined := by
  cases essentialTechnicalRequirement <;> cases formulatedMandatoryStandard <;> decide

theorem art10_violation_iff (essentialTechnicalRequirement formulatedMandatoryStandard : FactStatus) :
    (art10MandatoryNational.expected essentialTechnicalRequirement formulatedMandatoryStandard).violated = .established ↔
      essentialTechnicalRequirement = .established ∧ formulatedMandatoryStandard = .negated := by
  cases essentialTechnicalRequirement <;> cases formulatedMandatoryStandard <;> decide

theorem art10_violation_negated_iff (essentialTechnicalRequirement formulatedMandatoryStandard : FactStatus) :
    (art10MandatoryNational.expected essentialTechnicalRequirement formulatedMandatoryStandard).violated = .negated ↔
      essentialTechnicalRequirement = .negated ∨ formulatedMandatoryStandard = .established := by
  cases essentialTechnicalRequirement <;> cases formulatedMandatoryStandard <;> decide

theorem art10_violation_undetermined_iff (essentialTechnicalRequirement formulatedMandatoryStandard : FactStatus) :
    (art10MandatoryNational.expected essentialTechnicalRequirement formulatedMandatoryStandard).violated = .undetermined ↔
      essentialTechnicalRequirement ≠ .negated ∧ formulatedMandatoryStandard ≠ .established ∧
        (essentialTechnicalRequirement = .undetermined ∨ formulatedMandatoryStandard = .undetermined) := by
  cases essentialTechnicalRequirement <;> cases formulatedMandatoryStandard <;> decide

theorem art10_boundaries :
    (art10MandatoryNational.expected .established .negated).violated = .established ∧
    (art10MandatoryNational.expected .established .established).violated = .negated ∧
    (art10MandatoryNational.expected .negated .negated).violated = .negated ∧
    (art10MandatoryNational.expected .established .negated).dutyApplies = .established := by
  decide

theorem art10_unknown_boundaries :
    (art10MandatoryNational.expected .established .undetermined).violated = .undetermined ∧
    (art10MandatoryNational.expected .undetermined .negated).violated = .undetermined ∧
    (art10MandatoryNational.expected .undetermined .established).violated = .negated ∧
    (art10MandatoryNational.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第10条第2款第三句：对拟制定的强制性国家标准是否符合第1款规定进行立项审查的义务与违反。 -/
@[legal_model] structure Art10ReviewOutcome where
  /-- 对立项是否符合第10条第1款规定进行立项审查的义务成立。 -/
  dutyApplies : FactStatus
  /-- 未对立项是否符合第10条第1款规定进行立项审查，或者未对符合规定的予以立项。 -/
  violated : FactStatus

@[legal_model] def art10ProjectReview :
    LegalModel (FactStatus → FactStatus → Art10ReviewOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_007", "2018-01-01", 10, "2"⟩,
       "国务院有关行政主管部门依据职责负责强制性国家标准的项目提出、组织起草、征求意见和技术审查。国务院标准化行政主管部门负责强制性国家标准的立项、编号和对外通报。国务院标准化行政主管部门应当对拟制定的强制性国家标准是否符合前款规定进行立项审查，对符合前款规定的予以立项。"⟩
     methods := [.literal]
     conclusion := "拟制定强制性国家标准（`proposedMandatoryStandard`）时，对立项是否符合第10条第1款规定进行立项审查的义务（`dutyApplies`）成立；拟制定确认而未对立项进行审查（`projectReviewed` 明确否定）时违反（`violated`）成立；拟制定成立而审查与否未定时未定。"
     scopeNote := "只核第10条第2款第三句的立项审查义务。拟制定强制性国家标准的事实、是否符合第10条第1款规定的判断以及对符合规定的予以立项作为外部事实提供。第2款前两句的主管部门分工、第3款的立项建议与决定、第4款的批准发布不在本模型展开。"
     externalFacts := [
       "拟制定强制性国家标准的事实",
       "国务院标准化行政主管部门对立项是否符合第10条第1款规定进行立项审查并对符合规定的予以立项的事实"
     ] },
   fun proposedMandatoryStandard projectReviewed =>
     { dutyApplies := proposedMandatoryStandard
       violated := proposedMandatoryStandard.and projectReviewed.not }⟩

theorem art10_review_duty_iff (proposedMandatoryStandard projectReviewed : FactStatus) :
    (art10ProjectReview.expected proposedMandatoryStandard projectReviewed).dutyApplies = .established ↔
      proposedMandatoryStandard = .established := by
  cases proposedMandatoryStandard <;> cases projectReviewed <;> decide

theorem art10_review_duty_negated_iff (proposedMandatoryStandard projectReviewed : FactStatus) :
    (art10ProjectReview.expected proposedMandatoryStandard projectReviewed).dutyApplies = .negated ↔
      proposedMandatoryStandard = .negated := by
  cases proposedMandatoryStandard <;> cases projectReviewed <;> decide

theorem art10_review_duty_undetermined_iff (proposedMandatoryStandard projectReviewed : FactStatus) :
    (art10ProjectReview.expected proposedMandatoryStandard projectReviewed).dutyApplies = .undetermined ↔
      proposedMandatoryStandard = .undetermined := by
  cases proposedMandatoryStandard <;> cases projectReviewed <;> decide

theorem art10_review_violation_iff (proposedMandatoryStandard projectReviewed : FactStatus) :
    (art10ProjectReview.expected proposedMandatoryStandard projectReviewed).violated = .established ↔
      proposedMandatoryStandard = .established ∧ projectReviewed = .negated := by
  cases proposedMandatoryStandard <;> cases projectReviewed <;> decide

theorem art10_review_violation_negated_iff (proposedMandatoryStandard projectReviewed : FactStatus) :
    (art10ProjectReview.expected proposedMandatoryStandard projectReviewed).violated = .negated ↔
      proposedMandatoryStandard = .negated ∨ projectReviewed = .established := by
  cases proposedMandatoryStandard <;> cases projectReviewed <;> decide

theorem art10_review_violation_undetermined_iff (proposedMandatoryStandard projectReviewed : FactStatus) :
    (art10ProjectReview.expected proposedMandatoryStandard projectReviewed).violated = .undetermined ↔
      proposedMandatoryStandard ≠ .negated ∧ projectReviewed ≠ .established ∧
        (proposedMandatoryStandard = .undetermined ∨ projectReviewed = .undetermined) := by
  cases proposedMandatoryStandard <;> cases projectReviewed <;> decide

theorem art10_review_boundaries :
    (art10ProjectReview.expected .established .negated).violated = .established ∧
    (art10ProjectReview.expected .established .established).violated = .negated ∧
    (art10ProjectReview.expected .negated .negated).violated = .negated ∧
    (art10ProjectReview.expected .established .negated).dutyApplies = .established := by
  decide

theorem art10_review_unknown_boundaries :
    (art10ProjectReview.expected .established .undetermined).violated = .undetermined ∧
    (art10ProjectReview.expected .undetermined .negated).violated = .undetermined ∧
    (art10ProjectReview.expected .undetermined .established).violated = .negated ∧
    (art10ProjectReview.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第14条：急需标准项目的优先立项与及时完成义务及违反。 -/
@[legal_model] structure Art14PriorityOutcome where
  /-- 优先立项并及时完成的义务成立。 -/
  dutyApplies : FactStatus
  /-- 未优先立项或者未及时完成标准项目。 -/
  violated : FactStatus

@[legal_model] def art14Priority :
    LegalModel (FactStatus → FactStatus → Art14PriorityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_007", "2018-01-01", 14, "1"⟩,
       "对保障人身健康和生命财产安全、国家安全、生态环境安全以及经济社会发展所急需的标准项目，制定标准的行政主管部门应当优先立项并及时完成。"⟩
     methods := [.literal]
     conclusion := "标准项目属于保障人身健康和生命财产安全、国家安全、生态环境安全以及经济社会发展所急需（`urgentStandardProject`）时，优先立项并及时完成的义务（`dutyApplies`）成立；义务成立而未优先立项或者未及时完成（`prioritizedAndTimely` 明确否定）时违反（`violated`）成立；义务成立而履行与否未定时未定。"
     scopeNote := "只核第14条的优先立项与及时完成义务。“急需”的判断、制定标准的行政主管部门的确定以及是否优先立项、是否及时完成由外部事实提供。"
     externalFacts := [
       "标准项目属于保障人身健康和生命财产安全、国家安全、生态环境安全以及经济社会发展所急需",
       "制定标准的行政主管部门优先立项并及时完成的事实"
     ] },
   fun urgentStandardProject prioritizedAndTimely =>
     { dutyApplies := urgentStandardProject
       violated := urgentStandardProject.and prioritizedAndTimely.not }⟩

theorem art14_duty_iff (urgentStandardProject prioritizedAndTimely : FactStatus) :
    (art14Priority.expected urgentStandardProject prioritizedAndTimely).dutyApplies = .established ↔
      urgentStandardProject = .established := by
  cases urgentStandardProject <;> cases prioritizedAndTimely <;> decide

theorem art14_duty_negated_iff (urgentStandardProject prioritizedAndTimely : FactStatus) :
    (art14Priority.expected urgentStandardProject prioritizedAndTimely).dutyApplies = .negated ↔
      urgentStandardProject = .negated := by
  cases urgentStandardProject <;> cases prioritizedAndTimely <;> decide

theorem art14_duty_undetermined_iff (urgentStandardProject prioritizedAndTimely : FactStatus) :
    (art14Priority.expected urgentStandardProject prioritizedAndTimely).dutyApplies = .undetermined ↔
      urgentStandardProject = .undetermined := by
  cases urgentStandardProject <;> cases prioritizedAndTimely <;> decide

theorem art14_violation_iff (urgentStandardProject prioritizedAndTimely : FactStatus) :
    (art14Priority.expected urgentStandardProject prioritizedAndTimely).violated = .established ↔
      urgentStandardProject = .established ∧ prioritizedAndTimely = .negated := by
  cases urgentStandardProject <;> cases prioritizedAndTimely <;> decide

theorem art14_violation_negated_iff (urgentStandardProject prioritizedAndTimely : FactStatus) :
    (art14Priority.expected urgentStandardProject prioritizedAndTimely).violated = .negated ↔
      urgentStandardProject = .negated ∨ prioritizedAndTimely = .established := by
  cases urgentStandardProject <;> cases prioritizedAndTimely <;> decide

theorem art14_violation_undetermined_iff (urgentStandardProject prioritizedAndTimely : FactStatus) :
    (art14Priority.expected urgentStandardProject prioritizedAndTimely).violated = .undetermined ↔
      urgentStandardProject ≠ .negated ∧ prioritizedAndTimely ≠ .established ∧
        (urgentStandardProject = .undetermined ∨ prioritizedAndTimely = .undetermined) := by
  cases urgentStandardProject <;> cases prioritizedAndTimely <;> decide

theorem art14_boundaries :
    (art14Priority.expected .established .negated).violated = .established ∧
    (art14Priority.expected .established .established).violated = .negated ∧
    (art14Priority.expected .negated .negated).violated = .negated ∧
    (art14Priority.expected .established .negated).dutyApplies = .established := by
  decide

theorem art14_unknown_boundaries :
    (art14Priority.expected .established .undetermined).violated = .undetermined ∧
    (art14Priority.expected .undetermined .negated).violated = .undetermined ∧
    (art14Priority.expected .undetermined .established).violated = .negated ∧
    (art14Priority.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第15条：制定强制性标准、推荐性标准的需求调查、论证评估与征求意见义务及违反。 -/
@[legal_model] structure Art15ProcedureOutcome where
  /-- 立项需求调查、必要性可行性论证评估以及制定过程征求意见、调查分析、实验论证并协调配套的义务成立。 -/
  dutyApplies : FactStatus
  /-- 未完成立项需求调查、论证评估或者制定过程的征求意见、调查分析、实验论证、协调配套。 -/
  violated : FactStatus

@[legal_model] def art15Procedure :
    LegalModel (FactStatus → FactStatus → Art15ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_007", "2018-01-01", 15, "1"⟩,
       "制定强制性标准、推荐性标准，应当在立项时对有关行政主管部门、企业、社会团体、消费者和教育、科研机构等方面的实际需求进行调查，对制定标准的必要性、可行性进行论证评估；在制定过程中，应当按照便捷有效的原则采取多种方式征求意见，组织对标准相关事项进行调查分析、实验、论证，并做到有关标准之间的协调配套。"⟩
     methods := [.literal]
     conclusion := "制定强制性标准、推荐性标准（`formulatesMandatoryOrRecommended`）时，立项需求调查、必要性可行性论证评估以及制定过程征求意见、调查分析、实验论证并协调配套的义务（`dutyApplies`）成立；义务成立而未完成相应程序（`proceduresCompleted` 明确否定）时违反（`violated`）成立；义务成立而程序完成与否未定时未定。"
     scopeNote := "只核第15条的制定程序义务。标准是否属于强制性标准、推荐性标准由外部事实认定；“实际需求调查、必要性可行性论证评估”“便捷有效原则”“多种方式征求意见”“协调配套”等具体做法的完成情况作为外部事实提供。"
     externalFacts := [
       "制定的是强制性标准、推荐性标准的事实",
       "立项时完成实际需求调查与必要性、可行性论证评估，制定过程中多种方式征求意见、组织调查分析、实验、论证并做到协调配套的事实"
     ] },
   fun formulatesMandatoryOrRecommended proceduresCompleted =>
     { dutyApplies := formulatesMandatoryOrRecommended
       violated := formulatesMandatoryOrRecommended.and proceduresCompleted.not }⟩

theorem art15_duty_iff (formulatesMandatoryOrRecommended proceduresCompleted : FactStatus) :
    (art15Procedure.expected formulatesMandatoryOrRecommended proceduresCompleted).dutyApplies = .established ↔
      formulatesMandatoryOrRecommended = .established := by
  cases formulatesMandatoryOrRecommended <;> cases proceduresCompleted <;> decide

theorem art15_duty_negated_iff (formulatesMandatoryOrRecommended proceduresCompleted : FactStatus) :
    (art15Procedure.expected formulatesMandatoryOrRecommended proceduresCompleted).dutyApplies = .negated ↔
      formulatesMandatoryOrRecommended = .negated := by
  cases formulatesMandatoryOrRecommended <;> cases proceduresCompleted <;> decide

theorem art15_duty_undetermined_iff (formulatesMandatoryOrRecommended proceduresCompleted : FactStatus) :
    (art15Procedure.expected formulatesMandatoryOrRecommended proceduresCompleted).dutyApplies = .undetermined ↔
      formulatesMandatoryOrRecommended = .undetermined := by
  cases formulatesMandatoryOrRecommended <;> cases proceduresCompleted <;> decide

theorem art15_violation_iff (formulatesMandatoryOrRecommended proceduresCompleted : FactStatus) :
    (art15Procedure.expected formulatesMandatoryOrRecommended proceduresCompleted).violated = .established ↔
      formulatesMandatoryOrRecommended = .established ∧ proceduresCompleted = .negated := by
  cases formulatesMandatoryOrRecommended <;> cases proceduresCompleted <;> decide

theorem art15_violation_negated_iff (formulatesMandatoryOrRecommended proceduresCompleted : FactStatus) :
    (art15Procedure.expected formulatesMandatoryOrRecommended proceduresCompleted).violated = .negated ↔
      formulatesMandatoryOrRecommended = .negated ∨ proceduresCompleted = .established := by
  cases formulatesMandatoryOrRecommended <;> cases proceduresCompleted <;> decide

theorem art15_violation_undetermined_iff (formulatesMandatoryOrRecommended proceduresCompleted : FactStatus) :
    (art15Procedure.expected formulatesMandatoryOrRecommended proceduresCompleted).violated = .undetermined ↔
      formulatesMandatoryOrRecommended ≠ .negated ∧ proceduresCompleted ≠ .established ∧
        (formulatesMandatoryOrRecommended = .undetermined ∨ proceduresCompleted = .undetermined) := by
  cases formulatesMandatoryOrRecommended <;> cases proceduresCompleted <;> decide

theorem art15_boundaries :
    (art15Procedure.expected .established .negated).violated = .established ∧
    (art15Procedure.expected .established .established).violated = .negated ∧
    (art15Procedure.expected .negated .negated).violated = .negated ∧
    (art15Procedure.expected .established .negated).dutyApplies = .established := by
  decide

theorem art15_unknown_boundaries :
    (art15Procedure.expected .established .undetermined).violated = .undetermined ∧
    (art15Procedure.expected .undetermined .negated).violated = .undetermined ∧
    (art15Procedure.expected .undetermined .established).violated = .negated ∧
    (art15Procedure.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第16条：制定推荐性标准时组织标准化技术委员会或者专家组的义务及违反。 -/
@[legal_model] structure Art16CommitteeOutcome where
  /-- 组织标准化技术委员会或者专家组的义务成立。 -/
  dutyApplies : FactStatus
  /-- 未组织标准化技术委员会，且未组成时未成立专家组承担标准的起草、技术审查工作。 -/
  violated : FactStatus

@[legal_model] def art16Committee :
    LegalModel (FactStatus → FactStatus → Art16CommitteeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_007", "2018-01-01", 16, "1"⟩,
       "制定推荐性标准，应当组织由相关方组成的标准化技术委员会，承担标准的起草、技术审查工作。制定强制性标准，可以委托相关标准化技术委员会承担标准的起草、技术审查工作。未组成标准化技术委员会的，应当成立专家组承担相关标准的起草、技术审查工作。标准化技术委员会和专家组的组成应当具有广泛代表性。"⟩
     methods := [.literal]
     conclusion := "制定推荐性标准（`formulatesRecommendedStandard`）时，组织标准化技术委员会或者专家组的义务（`dutyApplies`）成立；义务成立而未组织标准化技术委员会或者未成立专家组（`committeeOrExpertGroup` 明确否定）时违反（`violated`）成立；义务成立而组织与否未定时未定。"
     scopeNote := "只核第16条推荐性标准的起草、技术审查组织义务。制定强制性标准可以委托相关标准化技术委员会，属于授权而非义务，不在本模型判断；未组成标准化技术委员会时成立专家组的要求并入同一义务。技术委员会和专家组组成是否具有广泛代表性作为外部事实提供。"
     externalFacts := [
       "制定的是推荐性标准的事实",
       "组织标准化技术委员会或者未组成时成立专家组承担起草、技术审查的事实"
     ] },
   fun formulatesRecommendedStandard committeeOrExpertGroup =>
     { dutyApplies := formulatesRecommendedStandard
       violated := formulatesRecommendedStandard.and committeeOrExpertGroup.not }⟩

theorem art16_duty_iff (formulatesRecommendedStandard committeeOrExpertGroup : FactStatus) :
    (art16Committee.expected formulatesRecommendedStandard committeeOrExpertGroup).dutyApplies = .established ↔
      formulatesRecommendedStandard = .established := by
  cases formulatesRecommendedStandard <;> cases committeeOrExpertGroup <;> decide

theorem art16_duty_negated_iff (formulatesRecommendedStandard committeeOrExpertGroup : FactStatus) :
    (art16Committee.expected formulatesRecommendedStandard committeeOrExpertGroup).dutyApplies = .negated ↔
      formulatesRecommendedStandard = .negated := by
  cases formulatesRecommendedStandard <;> cases committeeOrExpertGroup <;> decide

theorem art16_duty_undetermined_iff (formulatesRecommendedStandard committeeOrExpertGroup : FactStatus) :
    (art16Committee.expected formulatesRecommendedStandard committeeOrExpertGroup).dutyApplies = .undetermined ↔
      formulatesRecommendedStandard = .undetermined := by
  cases formulatesRecommendedStandard <;> cases committeeOrExpertGroup <;> decide

theorem art16_violation_iff (formulatesRecommendedStandard committeeOrExpertGroup : FactStatus) :
    (art16Committee.expected formulatesRecommendedStandard committeeOrExpertGroup).violated = .established ↔
      formulatesRecommendedStandard = .established ∧ committeeOrExpertGroup = .negated := by
  cases formulatesRecommendedStandard <;> cases committeeOrExpertGroup <;> decide

theorem art16_violation_negated_iff (formulatesRecommendedStandard committeeOrExpertGroup : FactStatus) :
    (art16Committee.expected formulatesRecommendedStandard committeeOrExpertGroup).violated = .negated ↔
      formulatesRecommendedStandard = .negated ∨ committeeOrExpertGroup = .established := by
  cases formulatesRecommendedStandard <;> cases committeeOrExpertGroup <;> decide

theorem art16_violation_undetermined_iff (formulatesRecommendedStandard committeeOrExpertGroup : FactStatus) :
    (art16Committee.expected formulatesRecommendedStandard committeeOrExpertGroup).violated = .undetermined ↔
      formulatesRecommendedStandard ≠ .negated ∧ committeeOrExpertGroup ≠ .established ∧
        (formulatesRecommendedStandard = .undetermined ∨ committeeOrExpertGroup = .undetermined) := by
  cases formulatesRecommendedStandard <;> cases committeeOrExpertGroup <;> decide

theorem art16_boundaries :
    (art16Committee.expected .established .negated).violated = .established ∧
    (art16Committee.expected .established .established).violated = .negated ∧
    (art16Committee.expected .negated .negated).violated = .negated ∧
    (art16Committee.expected .established .negated).dutyApplies = .established := by
  decide

theorem art16_unknown_boundaries :
    (art16Committee.expected .established .undetermined).violated = .undetermined ∧
    (art16Committee.expected .undetermined .negated).violated = .undetermined ∧
    (art16Committee.expected .undetermined .established).violated = .negated ∧
    (art16Committee.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第17条：强制性标准文本免费向社会公开的义务及违反。 -/
@[legal_model] structure Art17DisclosureOutcome where
  /-- 强制性标准文本免费向社会公开的义务成立。 -/
  dutyApplies : FactStatus
  /-- 未将强制性标准文本免费向社会公开。 -/
  violated : FactStatus

@[legal_model] def art17Disclosure :
    LegalModel (FactStatus → FactStatus → Art17DisclosureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_007", "2018-01-01", 17, "1"⟩,
       "强制性标准文本应当免费向社会公开。国家推动免费向社会公开推荐性标准文本。"⟩
     methods := [.literal]
     conclusion := "已经制定强制性标准（`mandatoryStandardAdopted`）时，强制性标准文本免费向社会公开的义务（`dutyApplies`）成立；义务成立而未免费向社会公开（`freePubliclyDisclosed` 明确否定）时违反（`violated`）成立；义务成立而公开与否未定时未定。"
     scopeNote := "只核第17条第1句强制性标准文本免费向社会公开的义务。国家推动免费向社会公开推荐性标准文本属于推动而非义务，不在本模型判断。公开渠道、公开范围以及是否仅收取成本费用等判断作为外部事实提供。"
     externalFacts := [
       "已经制定强制性标准的事实",
       "强制性标准文本免费向社会公开的事实"
     ] },
   fun mandatoryStandardAdopted freePubliclyDisclosed =>
     { dutyApplies := mandatoryStandardAdopted
       violated := mandatoryStandardAdopted.and freePubliclyDisclosed.not }⟩

theorem art17_duty_iff (mandatoryStandardAdopted freePubliclyDisclosed : FactStatus) :
    (art17Disclosure.expected mandatoryStandardAdopted freePubliclyDisclosed).dutyApplies = .established ↔
      mandatoryStandardAdopted = .established := by
  cases mandatoryStandardAdopted <;> cases freePubliclyDisclosed <;> decide

theorem art17_duty_negated_iff (mandatoryStandardAdopted freePubliclyDisclosed : FactStatus) :
    (art17Disclosure.expected mandatoryStandardAdopted freePubliclyDisclosed).dutyApplies = .negated ↔
      mandatoryStandardAdopted = .negated := by
  cases mandatoryStandardAdopted <;> cases freePubliclyDisclosed <;> decide

theorem art17_duty_undetermined_iff (mandatoryStandardAdopted freePubliclyDisclosed : FactStatus) :
    (art17Disclosure.expected mandatoryStandardAdopted freePubliclyDisclosed).dutyApplies = .undetermined ↔
      mandatoryStandardAdopted = .undetermined := by
  cases mandatoryStandardAdopted <;> cases freePubliclyDisclosed <;> decide

theorem art17_violation_iff (mandatoryStandardAdopted freePubliclyDisclosed : FactStatus) :
    (art17Disclosure.expected mandatoryStandardAdopted freePubliclyDisclosed).violated = .established ↔
      mandatoryStandardAdopted = .established ∧ freePubliclyDisclosed = .negated := by
  cases mandatoryStandardAdopted <;> cases freePubliclyDisclosed <;> decide

theorem art17_violation_negated_iff (mandatoryStandardAdopted freePubliclyDisclosed : FactStatus) :
    (art17Disclosure.expected mandatoryStandardAdopted freePubliclyDisclosed).violated = .negated ↔
      mandatoryStandardAdopted = .negated ∨ freePubliclyDisclosed = .established := by
  cases mandatoryStandardAdopted <;> cases freePubliclyDisclosed <;> decide

theorem art17_violation_undetermined_iff (mandatoryStandardAdopted freePubliclyDisclosed : FactStatus) :
    (art17Disclosure.expected mandatoryStandardAdopted freePubliclyDisclosed).violated = .undetermined ↔
      mandatoryStandardAdopted ≠ .negated ∧ freePubliclyDisclosed ≠ .established ∧
        (mandatoryStandardAdopted = .undetermined ∨ freePubliclyDisclosed = .undetermined) := by
  cases mandatoryStandardAdopted <;> cases freePubliclyDisclosed <;> decide

theorem art17_boundaries :
    (art17Disclosure.expected .established .negated).violated = .established ∧
    (art17Disclosure.expected .established .established).violated = .negated ∧
    (art17Disclosure.expected .negated .negated).violated = .negated ∧
    (art17Disclosure.expected .established .negated).dutyApplies = .established := by
  decide

theorem art17_unknown_boundaries :
    (art17Disclosure.expected .established .undetermined).violated = .undetermined ∧
    (art17Disclosure.expected .undetermined .negated).violated = .undetermined ∧
    (art17Disclosure.expected .undetermined .established).violated = .negated ∧
    (art17Disclosure.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第18条第2款：制定团体标准的原则与论证义务及违反。 -/
@[legal_model] structure Art18GroupStandardOutcome where
  /-- 遵循开放、透明、公平原则并组织调查分析、实验、论证的义务成立。 -/
  dutyApplies : FactStatus
  /-- 未遵循开放、透明、公平原则，或者未组织对标准相关事项进行调查分析、实验、论证。 -/
  violated : FactStatus

@[legal_model] def art18GroupStandard :
    LegalModel (FactStatus → FactStatus → Art18GroupStandardOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_007", "2018-01-01", 18, "2"⟩,
       "制定团体标准，应当遵循开放、透明、公平的原则，保证各参与主体获取相关信息，反映各参与主体的共同需求，并应当组织对标准相关事项进行调查分析、实验、论证。"⟩
     methods := [.literal]
     conclusion := "社会团体制定团体标准（`formulatesGroupStandard`）时，遵循开放、透明、公平原则并组织调查分析、实验、论证的义务（`dutyApplies`）成立；义务成立而未遵循原则或者未组织调查分析、实验、论证（`principlesFollowed` 明确否定）时违反（`violated`）成立；义务成立而遵守与否未定时未定。"
     scopeNote := "只核第18条第2款制定团体标准的原则与论证义务。团体标准由本团体成员约定采用或者按照本团体的规定供社会自愿采用，本模型不判断其自愿采用与效力，也不展开第18条第1款、第3款的鼓励与规范、引导、监督。"
     externalFacts := [
       "社会团体制定团体标准的事实",
       "遵循开放、透明、公平原则，保证参与主体获取信息、反映共同需求并组织调查分析、实验、论证的事实"
     ] },
   fun formulatesGroupStandard principlesFollowed =>
     { dutyApplies := formulatesGroupStandard
       violated := formulatesGroupStandard.and principlesFollowed.not }⟩

theorem art18_duty_iff (formulatesGroupStandard principlesFollowed : FactStatus) :
    (art18GroupStandard.expected formulatesGroupStandard principlesFollowed).dutyApplies = .established ↔
      formulatesGroupStandard = .established := by
  cases formulatesGroupStandard <;> cases principlesFollowed <;> decide

theorem art18_duty_negated_iff (formulatesGroupStandard principlesFollowed : FactStatus) :
    (art18GroupStandard.expected formulatesGroupStandard principlesFollowed).dutyApplies = .negated ↔
      formulatesGroupStandard = .negated := by
  cases formulatesGroupStandard <;> cases principlesFollowed <;> decide

theorem art18_duty_undetermined_iff (formulatesGroupStandard principlesFollowed : FactStatus) :
    (art18GroupStandard.expected formulatesGroupStandard principlesFollowed).dutyApplies = .undetermined ↔
      formulatesGroupStandard = .undetermined := by
  cases formulatesGroupStandard <;> cases principlesFollowed <;> decide

theorem art18_violation_iff (formulatesGroupStandard principlesFollowed : FactStatus) :
    (art18GroupStandard.expected formulatesGroupStandard principlesFollowed).violated = .established ↔
      formulatesGroupStandard = .established ∧ principlesFollowed = .negated := by
  cases formulatesGroupStandard <;> cases principlesFollowed <;> decide

theorem art18_violation_negated_iff (formulatesGroupStandard principlesFollowed : FactStatus) :
    (art18GroupStandard.expected formulatesGroupStandard principlesFollowed).violated = .negated ↔
      formulatesGroupStandard = .negated ∨ principlesFollowed = .established := by
  cases formulatesGroupStandard <;> cases principlesFollowed <;> decide

theorem art18_violation_undetermined_iff (formulatesGroupStandard principlesFollowed : FactStatus) :
    (art18GroupStandard.expected formulatesGroupStandard principlesFollowed).violated = .undetermined ↔
      formulatesGroupStandard ≠ .negated ∧ principlesFollowed ≠ .established ∧
        (formulatesGroupStandard = .undetermined ∨ principlesFollowed = .undetermined) := by
  cases formulatesGroupStandard <;> cases principlesFollowed <;> decide

theorem art18_boundaries :
    (art18GroupStandard.expected .established .negated).violated = .established ∧
    (art18GroupStandard.expected .established .established).violated = .negated ∧
    (art18GroupStandard.expected .negated .negated).violated = .negated ∧
    (art18GroupStandard.expected .established .negated).dutyApplies = .established := by
  decide

theorem art18_unknown_boundaries :
    (art18GroupStandard.expected .established .undetermined).violated = .undetermined ∧
    (art18GroupStandard.expected .undetermined .negated).violated = .undetermined ∧
    (art18GroupStandard.expected .undetermined .established).violated = .negated ∧
    (art18GroupStandard.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第21条第1款：推荐性国家标准、行业标准、地方标准、团体标准、企业标准的技术要求不得低于强制性国家标准相关技术要求。 -/
@[legal_model] def art21TechnicalFloor :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_007", "2018-01-01", 21, "1"⟩,
       "推荐性国家标准、行业标准、地方标准、团体标准、企业标准的技术要求不得低于强制性国家标准的相关技术要求。"⟩
     methods := [.literal]
     conclusion := "属于推荐性国家标准、行业标准、地方标准、团体标准、企业标准（`nonMandatoryStandard`）且技术要求低于强制性国家标准的相关技术要求（`belowMandatoryRequirement`）均确认时，违反第21条第1款成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第21条第1款技术要求不得低于强制性国家标准相关技术要求的底线。是否存在相关强制性国家标准、标准属于何种类型以及技术要求是否低于强制性国家标准，均作为外部事实提供。第21条第2款国家鼓励制定高于推荐性标准技术要求的团体标准、企业标准属于鼓励，不在本模型判断。"
     externalFacts := [
       "标准属于推荐性国家标准、行业标准、地方标准、团体标准、企业标准的事实",
       "存在相关强制性国家标准且该标准的技术要求低于其技术要求的事实"
     ] },
   fun nonMandatoryStandard belowMandatoryRequirement =>
     nonMandatoryStandard.and belowMandatoryRequirement⟩

theorem art21_iff (nonMandatoryStandard belowMandatoryRequirement : FactStatus) :
    art21TechnicalFloor.expected nonMandatoryStandard belowMandatoryRequirement = .established ↔
      nonMandatoryStandard = .established ∧ belowMandatoryRequirement = .established := by
  cases nonMandatoryStandard <;> cases belowMandatoryRequirement <;> decide

theorem art21_negated_iff (nonMandatoryStandard belowMandatoryRequirement : FactStatus) :
    art21TechnicalFloor.expected nonMandatoryStandard belowMandatoryRequirement = .negated ↔
      nonMandatoryStandard = .negated ∨ belowMandatoryRequirement = .negated := by
  cases nonMandatoryStandard <;> cases belowMandatoryRequirement <;> decide

theorem art21_undetermined_iff (nonMandatoryStandard belowMandatoryRequirement : FactStatus) :
    art21TechnicalFloor.expected nonMandatoryStandard belowMandatoryRequirement = .undetermined ↔
      nonMandatoryStandard ≠ .negated ∧ belowMandatoryRequirement ≠ .negated ∧
        (nonMandatoryStandard = .undetermined ∨ belowMandatoryRequirement = .undetermined) := by
  cases nonMandatoryStandard <;> cases belowMandatoryRequirement <;> decide

theorem art21_boundaries :
    art21TechnicalFloor.expected .established .established = .established ∧
    art21TechnicalFloor.expected .established .negated = .negated ∧
    art21TechnicalFloor.expected .negated .established = .negated ∧
    art21TechnicalFloor.expected .negated .negated = .negated := by
  decide

theorem art21_unknown_boundaries :
    art21TechnicalFloor.expected .established .undetermined = .undetermined ∧
    art21TechnicalFloor.expected .undetermined .established = .undetermined ∧
    art21TechnicalFloor.expected .negated .undetermined = .negated ∧
    art21TechnicalFloor.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第22条第2款：禁止利用标准实施妨碍商品、服务自由流通等排除、限制市场竞争的行为。 -/
@[legal_model] def art22Competition :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_007", "2018-01-01", 22, "2"⟩,
       "禁止利用标准实施妨碍商品、服务自由流通等排除、限制市场竞争的行为。"⟩
     methods := [.literal]
     conclusion := "利用标准（`usesStandard`）且实施妨碍商品、服务自由流通等排除、限制市场竞争的行为（`restrictsCompetition`）均确认时，违反第22条第2款禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第22条第2款禁止利用标准实施排除、限制市场竞争行为。是否构成排除、限制市场竞争依照反垄断法等法律、行政法规判断，作为外部事实提供；第22条第1款制定标准应当有利于科学合理利用资源等原则性要求不设单独模型。"
     externalFacts := [
       "利用标准的事实",
       "实施妨碍商品、服务自由流通等排除、限制市场竞争行为的事实"
     ] },
   fun usesStandard restrictsCompetition =>
     usesStandard.and restrictsCompetition⟩

theorem art22_iff (usesStandard restrictsCompetition : FactStatus) :
    art22Competition.expected usesStandard restrictsCompetition = .established ↔
      usesStandard = .established ∧ restrictsCompetition = .established := by
  cases usesStandard <;> cases restrictsCompetition <;> decide

theorem art22_negated_iff (usesStandard restrictsCompetition : FactStatus) :
    art22Competition.expected usesStandard restrictsCompetition = .negated ↔
      usesStandard = .negated ∨ restrictsCompetition = .negated := by
  cases usesStandard <;> cases restrictsCompetition <;> decide

theorem art22_undetermined_iff (usesStandard restrictsCompetition : FactStatus) :
    art22Competition.expected usesStandard restrictsCompetition = .undetermined ↔
      usesStandard ≠ .negated ∧ restrictsCompetition ≠ .negated ∧
        (usesStandard = .undetermined ∨ restrictsCompetition = .undetermined) := by
  cases usesStandard <;> cases restrictsCompetition <;> decide

theorem art22_boundaries :
    art22Competition.expected .established .established = .established ∧
    art22Competition.expected .established .negated = .negated ∧
    art22Competition.expected .negated .established = .negated ∧
    art22Competition.expected .negated .negated = .negated := by
  decide

theorem art22_unknown_boundaries :
    art22Competition.expected .established .undetermined = .undetermined ∧
    art22Competition.expected .undetermined .established = .undetermined ∧
    art22Competition.expected .negated .undetermined = .negated ∧
    art22Competition.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第25条：不符合强制性标准的产品、服务不得生产、销售、进口或者提供。 -/
@[legal_model] def art25NonCompliantProducts :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_007", "2018-01-01", 25, "1"⟩,
       "不符合强制性标准的产品、服务，不得生产、销售、进口或者提供。"⟩
     methods := [.literal]
     conclusion := "产品、服务不符合强制性标准（`nonCompliantProductOrService`）且实施生产、销售、进口或者提供行为（`marketConduct`）均确认时，违反第25条禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第25条不符合强制性标准的产品、服务不得生产、销售、进口或者提供的禁止。产品、服务是否符合强制性标准，行为属于生产、销售、进口还是提供，由外部事实提供；出口产品、服务的技术要求按照合同约定执行（第26条）不在本模型判断。"
     externalFacts := [
       "产品、服务不符合强制性标准的事实",
       "实施了生产、销售、进口或者提供行为的事实"
     ] },
   fun nonCompliantProductOrService marketConduct =>
     nonCompliantProductOrService.and marketConduct⟩

theorem art25_iff (nonCompliantProductOrService marketConduct : FactStatus) :
    art25NonCompliantProducts.expected nonCompliantProductOrService marketConduct = .established ↔
      nonCompliantProductOrService = .established ∧ marketConduct = .established := by
  cases nonCompliantProductOrService <;> cases marketConduct <;> decide

theorem art25_negated_iff (nonCompliantProductOrService marketConduct : FactStatus) :
    art25NonCompliantProducts.expected nonCompliantProductOrService marketConduct = .negated ↔
      nonCompliantProductOrService = .negated ∨ marketConduct = .negated := by
  cases nonCompliantProductOrService <;> cases marketConduct <;> decide

theorem art25_undetermined_iff (nonCompliantProductOrService marketConduct : FactStatus) :
    art25NonCompliantProducts.expected nonCompliantProductOrService marketConduct = .undetermined ↔
      nonCompliantProductOrService ≠ .negated ∧ marketConduct ≠ .negated ∧
        (nonCompliantProductOrService = .undetermined ∨ marketConduct = .undetermined) := by
  cases nonCompliantProductOrService <;> cases marketConduct <;> decide

theorem art25_boundaries :
    art25NonCompliantProducts.expected .established .established = .established ∧
    art25NonCompliantProducts.expected .established .negated = .negated ∧
    art25NonCompliantProducts.expected .negated .established = .negated ∧
    art25NonCompliantProducts.expected .negated .negated = .negated := by
  decide

theorem art25_unknown_boundaries :
    art25NonCompliantProducts.expected .established .undetermined = .undetermined ∧
    art25NonCompliantProducts.expected .undetermined .established = .undetermined ∧
    art25NonCompliantProducts.expected .negated .undetermined = .negated ∧
    art25NonCompliantProducts.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第28条：企业研制新产品、改进产品，进行技术改造应当符合本法规定的标准化要求。 -/
@[legal_model] structure Art28StandardizationOutcome where
  /-- 符合本法规定的标准化要求的义务成立。 -/
  dutyApplies : FactStatus
  /-- 研制新产品、改进产品或者进行技术改造，不符合本法规定的标准化要求。 -/
  violated : FactStatus

@[legal_model] def art28NewProducts :
    LegalModel (FactStatus → FactStatus → Art28StandardizationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_007", "2018-01-01", 28, "1"⟩,
       "企业研制新产品、改进产品，进行技术改造，应当符合本法规定的标准化要求。"⟩
     methods := [.literal]
     conclusion := "企业研制新产品、改进产品或者进行技术改造（`developsOrTransforms`）时，符合本法规定的标准化要求的义务（`dutyApplies`）成立；义务成立而不符合标准化要求（`meetsStandardizationRequirements` 明确否定）时违反（`violated`）成立；义务成立而符合与否未定时未定。"
     scopeNote := "只核第28条企业研制新产品、改进产品、技术改造应当符合本法规定的标准化要求。“本法规定的标准化要求”的具体内容（包括第21条技术要求底线的适用）与第27条企业公开标准的符合性分别见其他模型或作为外部事实提供。"
     externalFacts := [
       "企业研制新产品、改进产品或者进行技术改造的事实",
       "符合本法规定的标准化要求的事实"
     ] },
   fun developsOrTransforms meetsStandardizationRequirements =>
     { dutyApplies := developsOrTransforms
       violated := developsOrTransforms.and meetsStandardizationRequirements.not }⟩

theorem art28_duty_iff (developsOrTransforms meetsStandardizationRequirements : FactStatus) :
    (art28NewProducts.expected developsOrTransforms meetsStandardizationRequirements).dutyApplies = .established ↔
      developsOrTransforms = .established := by
  cases developsOrTransforms <;> cases meetsStandardizationRequirements <;> decide

theorem art28_duty_negated_iff (developsOrTransforms meetsStandardizationRequirements : FactStatus) :
    (art28NewProducts.expected developsOrTransforms meetsStandardizationRequirements).dutyApplies = .negated ↔
      developsOrTransforms = .negated := by
  cases developsOrTransforms <;> cases meetsStandardizationRequirements <;> decide

theorem art28_duty_undetermined_iff (developsOrTransforms meetsStandardizationRequirements : FactStatus) :
    (art28NewProducts.expected developsOrTransforms meetsStandardizationRequirements).dutyApplies = .undetermined ↔
      developsOrTransforms = .undetermined := by
  cases developsOrTransforms <;> cases meetsStandardizationRequirements <;> decide

theorem art28_violation_iff (developsOrTransforms meetsStandardizationRequirements : FactStatus) :
    (art28NewProducts.expected developsOrTransforms meetsStandardizationRequirements).violated = .established ↔
      developsOrTransforms = .established ∧ meetsStandardizationRequirements = .negated := by
  cases developsOrTransforms <;> cases meetsStandardizationRequirements <;> decide

theorem art28_violation_negated_iff (developsOrTransforms meetsStandardizationRequirements : FactStatus) :
    (art28NewProducts.expected developsOrTransforms meetsStandardizationRequirements).violated = .negated ↔
      developsOrTransforms = .negated ∨ meetsStandardizationRequirements = .established := by
  cases developsOrTransforms <;> cases meetsStandardizationRequirements <;> decide

theorem art28_violation_undetermined_iff (developsOrTransforms meetsStandardizationRequirements : FactStatus) :
    (art28NewProducts.expected developsOrTransforms meetsStandardizationRequirements).violated = .undetermined ↔
      developsOrTransforms ≠ .negated ∧ meetsStandardizationRequirements ≠ .established ∧
        (developsOrTransforms = .undetermined ∨ meetsStandardizationRequirements = .undetermined) := by
  cases developsOrTransforms <;> cases meetsStandardizationRequirements <;> decide

theorem art28_boundaries :
    (art28NewProducts.expected .established .negated).violated = .established ∧
    (art28NewProducts.expected .established .established).violated = .negated ∧
    (art28NewProducts.expected .negated .negated).violated = .negated ∧
    (art28NewProducts.expected .established .negated).dutyApplies = .established := by
  decide

theorem art28_unknown_boundaries :
    (art28NewProducts.expected .established .undetermined).violated = .undetermined ∧
    (art28NewProducts.expected .undetermined .negated).violated = .undetermined ∧
    (art28NewProducts.expected .undetermined .established).violated = .negated ∧
    (art28NewProducts.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第36条：违反强制性标准或者不符合企业公开标准技术要求时承担民事责任的构成要件。 -/
@[legal_model] def art36CivilLiability :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_007", "2018-01-01", 36, "1"⟩,
       "生产、销售、进口产品或者提供服务不符合强制性标准，或者企业生产的产品、提供的服务不符合其公开标准的技术要求的，依法承担民事责任。"⟩
     methods := [.literal]
     conclusion := "生产、销售、进口产品或者提供服务不符合强制性标准（`violatesMandatoryStandard`），或者企业生产的产品、提供的服务不符合其公开标准的技术要求（`violatesPublicizedStandard`）任一确认时，承担民事责任的要件成立；两者均明确否定时责任要件否定；均未确认而仍有未核实项时未定。"
     scopeNote := "只核第36条承担民事责任的构成要件（两类不符合情形择一），不判断民事责任的归责原则、赔偿范围与诉讼时效。“依法承担民事责任”的具体责任形式与承担方式作为外部事实或规范指引，不在本模型展开。第37条的行政查处与刑事责任不在本模型判断。"
     externalFacts := [
       "生产、销售、进口产品或者提供服务不符合强制性标准的事实",
       "企业生产的产品、提供的服务不符合其公开标准技术要求的事实"
     ] },
   fun violatesMandatoryStandard violatesPublicizedStandard =>
     violatesMandatoryStandard.or violatesPublicizedStandard⟩

theorem art36_iff (violatesMandatoryStandard violatesPublicizedStandard : FactStatus) :
    art36CivilLiability.expected violatesMandatoryStandard violatesPublicizedStandard = .established ↔
      violatesMandatoryStandard = .established ∨ violatesPublicizedStandard = .established := by
  cases violatesMandatoryStandard <;> cases violatesPublicizedStandard <;> decide

theorem art36_negated_iff (violatesMandatoryStandard violatesPublicizedStandard : FactStatus) :
    art36CivilLiability.expected violatesMandatoryStandard violatesPublicizedStandard = .negated ↔
      violatesMandatoryStandard = .negated ∧ violatesPublicizedStandard = .negated := by
  cases violatesMandatoryStandard <;> cases violatesPublicizedStandard <;> decide

theorem art36_undetermined_iff (violatesMandatoryStandard violatesPublicizedStandard : FactStatus) :
    art36CivilLiability.expected violatesMandatoryStandard violatesPublicizedStandard = .undetermined ↔
      violatesMandatoryStandard ≠ .established ∧ violatesPublicizedStandard ≠ .established ∧
        (violatesMandatoryStandard = .undetermined ∨ violatesPublicizedStandard = .undetermined) := by
  cases violatesMandatoryStandard <;> cases violatesPublicizedStandard <;> decide

theorem art36_boundaries :
    art36CivilLiability.expected .established .negated = .established ∧
    art36CivilLiability.expected .negated .established = .established ∧
    art36CivilLiability.expected .negated .negated = .negated ∧
    art36CivilLiability.expected .undetermined .negated = .undetermined := by
  decide

theorem art36_unknown_boundaries :
    art36CivilLiability.expected .undetermined .negated = .undetermined ∧
    art36CivilLiability.expected .negated .undetermined = .undetermined ∧
    art36CivilLiability.expected .undetermined .undetermined = .undetermined ∧
    art36CivilLiability.expected .established .undetermined = .established := by
  decide

/-- 第38条：企业未依法公开其执行的标准时责令限期改正与逾期不改正后公示的适用条件。 -/
@[legal_model] structure Art38DisclosureOutcome where
  /-- 责令限期改正的适用条件成立。 -/
  orderApplies : FactStatus
  /-- 逾期不改正，在标准信息公共服务平台上公示。 -/
  publicationApplies : FactStatus

@[legal_model] def art38DisclosureOrder :
    LegalModel (FactStatus → FactStatus → Art38DisclosureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_007", "2018-01-01", 38, "1"⟩,
       "企业未依照本法规定公开其执行的标准的，由标准化行政主管部门责令限期改正；逾期不改正的，在标准信息公共服务平台上公示。"⟩
     methods := [.literal]
     conclusion := "企业未依照本法规定公开其执行的标准（`failsToDisclose`）时，责令限期改正（`orderApplies`）成立；未依法公开且在责令限期内未改正（`correctedWithinPeriod` 明确否定）时，在标准信息公共服务平台上公示（`publicationApplies`）成立。"
     scopeNote := "只核第38条责令限期改正与逾期不改正后公示的适用条件。企业是否依照本法规定公开其执行的标准（与第27条相关）、是否在责令限期内改正作为外部事实提供；公示平台的技术操作与责令期限的具体长度不在本模型判断。"
     externalFacts := [
       "企业未依照本法规定公开其执行的标准的事实",
       "企业在标准化行政主管部门责令限期改正的期限内改正的事实"
     ] },
   fun failsToDisclose correctedWithinPeriod =>
     { orderApplies := failsToDisclose
       publicationApplies := failsToDisclose.and correctedWithinPeriod.not }⟩

theorem art38_order_iff (failsToDisclose correctedWithinPeriod : FactStatus) :
    (art38DisclosureOrder.expected failsToDisclose correctedWithinPeriod).orderApplies = .established ↔
      failsToDisclose = .established := by
  cases failsToDisclose <;> cases correctedWithinPeriod <;> decide

theorem art38_order_negated_iff (failsToDisclose correctedWithinPeriod : FactStatus) :
    (art38DisclosureOrder.expected failsToDisclose correctedWithinPeriod).orderApplies = .negated ↔
      failsToDisclose = .negated := by
  cases failsToDisclose <;> cases correctedWithinPeriod <;> decide

theorem art38_order_undetermined_iff (failsToDisclose correctedWithinPeriod : FactStatus) :
    (art38DisclosureOrder.expected failsToDisclose correctedWithinPeriod).orderApplies = .undetermined ↔
      failsToDisclose = .undetermined := by
  cases failsToDisclose <;> cases correctedWithinPeriod <;> decide

theorem art38_publication_iff (failsToDisclose correctedWithinPeriod : FactStatus) :
    (art38DisclosureOrder.expected failsToDisclose correctedWithinPeriod).publicationApplies = .established ↔
      failsToDisclose = .established ∧ correctedWithinPeriod = .negated := by
  cases failsToDisclose <;> cases correctedWithinPeriod <;> decide

theorem art38_publication_negated_iff (failsToDisclose correctedWithinPeriod : FactStatus) :
    (art38DisclosureOrder.expected failsToDisclose correctedWithinPeriod).publicationApplies = .negated ↔
      failsToDisclose = .negated ∨ correctedWithinPeriod = .established := by
  cases failsToDisclose <;> cases correctedWithinPeriod <;> decide

theorem art38_publication_undetermined_iff (failsToDisclose correctedWithinPeriod : FactStatus) :
    (art38DisclosureOrder.expected failsToDisclose correctedWithinPeriod).publicationApplies = .undetermined ↔
      failsToDisclose ≠ .negated ∧ correctedWithinPeriod ≠ .established ∧
        (failsToDisclose = .undetermined ∨ correctedWithinPeriod = .undetermined) := by
  cases failsToDisclose <;> cases correctedWithinPeriod <;> decide

theorem art38_boundaries :
    (art38DisclosureOrder.expected .established .negated).publicationApplies = .established ∧
    (art38DisclosureOrder.expected .established .established).publicationApplies = .negated ∧
    (art38DisclosureOrder.expected .negated .negated).publicationApplies = .negated ∧
    (art38DisclosureOrder.expected .established .negated).orderApplies = .established := by
  decide

theorem art38_unknown_boundaries :
    (art38DisclosureOrder.expected .established .undetermined).publicationApplies = .undetermined ∧
    (art38DisclosureOrder.expected .undetermined .negated).publicationApplies = .undetermined ∧
    (art38DisclosureOrder.expected .undetermined .established).publicationApplies = .negated ∧
    (art38DisclosureOrder.expected .undetermined .undetermined).orderApplies = .undetermined := by
  decide

end CnLaw.Semantics.Economic.Standardization.FormulationAndRequirements
