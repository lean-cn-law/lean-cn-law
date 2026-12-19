import CnLaw.Kernel.LegalModel.Attributes

/-!
# 反垄断法：垄断协议、滥用市场支配地位与经营者集中申报

《中华人民共和国反垄断法》（`cn_05_041`，2022-08-01 施行）第5条第2款、第7条、第9条、
第17条、第18条、第19条、第20条、第21条、第22条、第27条、第29条、第30条第1款的语义模型。
每个模型只覆盖条文的一个义务、禁止、豁免、申报期限结构，三态取值采用强 Kleene 逻辑，具体边界由定理逐格锁定。
-/

namespace CnLaw.Semantics.Economic.AntiMonopoly.ConductAndFiling

open CnLaw CnLaw.Organization

/-- 第5条第2款：制定涉及市场主体经济活动的规定时的公平竞争审查义务与违反。 -/
@[legal_model] structure Art5ReviewOutcome where
  /-- 公平竞争审查义务成立。 -/
  dutyApplies : FactStatus
  /-- 制定涉及市场主体经济活动的规定而未进行公平竞争审查。 -/
  violated : FactStatus

@[legal_model] def art5FairCompetitionReview :
    LegalModel (FactStatus → FactStatus → Art5ReviewOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_041", "2022-08-01", 5, "2"⟩,
       "行政机关和法律、法规授权的具有管理公共事务职能的组织在制定涉及市场主体经济活动的规定时，应当进行公平竞争审查。"⟩
     methods := [.literal]
     conclusion := "行政机关和法律、法规授权的具有管理公共事务职能的组织制定涉及市场主体经济活动的规定（`ruleOnMarketEntityActivities`）时，公平竞争审查义务（`dutyApplies`）成立；义务成立而未进行公平竞争审查（`fairCompetitionReviewConducted` 明确否定）时违反（`violated`）成立；义务成立而是否审查未定时未定。"
     scopeNote := "只核第5条第2款制定涉及市场主体经济活动的规定时的公平竞争审查义务。制定主体属于行政机关或者法律、法规授权的具有管理公共事务职能的组织、规定属于涉及市场主体经济活动的规定以及是否进行公平竞争审查，均作为外部事实提供。第5条第1款国家建立健全公平竞争审查制度的制度性规定、公平竞争审查的具体标准与例外不在本模型展开。"
     externalFacts := [
       "行政机关或者法律、法规授权的具有管理公共事务职能的组织制定涉及市场主体经济活动的规定",
       "进行公平竞争审查的事实"
     ] },
   fun ruleOnMarketEntityActivities fairCompetitionReviewConducted =>
     { dutyApplies := ruleOnMarketEntityActivities
       violated := ruleOnMarketEntityActivities.and fairCompetitionReviewConducted.not }⟩

theorem art5_duty_iff (ruleOnMarketEntityActivities fairCompetitionReviewConducted : FactStatus) :
    (art5FairCompetitionReview.expected ruleOnMarketEntityActivities fairCompetitionReviewConducted).dutyApplies = .established ↔
      ruleOnMarketEntityActivities = .established := by
  cases ruleOnMarketEntityActivities <;> cases fairCompetitionReviewConducted <;> decide

theorem art5_duty_negated_iff (ruleOnMarketEntityActivities fairCompetitionReviewConducted : FactStatus) :
    (art5FairCompetitionReview.expected ruleOnMarketEntityActivities fairCompetitionReviewConducted).dutyApplies = .negated ↔
      ruleOnMarketEntityActivities = .negated := by
  cases ruleOnMarketEntityActivities <;> cases fairCompetitionReviewConducted <;> decide

theorem art5_duty_undetermined_iff (ruleOnMarketEntityActivities fairCompetitionReviewConducted : FactStatus) :
    (art5FairCompetitionReview.expected ruleOnMarketEntityActivities fairCompetitionReviewConducted).dutyApplies = .undetermined ↔
      ruleOnMarketEntityActivities = .undetermined := by
  cases ruleOnMarketEntityActivities <;> cases fairCompetitionReviewConducted <;> decide

theorem art5_violation_iff (ruleOnMarketEntityActivities fairCompetitionReviewConducted : FactStatus) :
    (art5FairCompetitionReview.expected ruleOnMarketEntityActivities fairCompetitionReviewConducted).violated = .established ↔
      ruleOnMarketEntityActivities = .established ∧ fairCompetitionReviewConducted = .negated := by
  cases ruleOnMarketEntityActivities <;> cases fairCompetitionReviewConducted <;> decide

theorem art5_violation_negated_iff (ruleOnMarketEntityActivities fairCompetitionReviewConducted : FactStatus) :
    (art5FairCompetitionReview.expected ruleOnMarketEntityActivities fairCompetitionReviewConducted).violated = .negated ↔
      ruleOnMarketEntityActivities = .negated ∨ fairCompetitionReviewConducted = .established := by
  cases ruleOnMarketEntityActivities <;> cases fairCompetitionReviewConducted <;> decide

theorem art5_violation_undetermined_iff (ruleOnMarketEntityActivities fairCompetitionReviewConducted : FactStatus) :
    (art5FairCompetitionReview.expected ruleOnMarketEntityActivities fairCompetitionReviewConducted).violated = .undetermined ↔
      ruleOnMarketEntityActivities ≠ .negated ∧ fairCompetitionReviewConducted ≠ .established ∧
        (ruleOnMarketEntityActivities = .undetermined ∨ fairCompetitionReviewConducted = .undetermined) := by
  cases ruleOnMarketEntityActivities <;> cases fairCompetitionReviewConducted <;> decide

theorem art5_boundaries :
    (art5FairCompetitionReview.expected .established .negated).violated = .established ∧
    (art5FairCompetitionReview.expected .established .established).violated = .negated ∧
    (art5FairCompetitionReview.expected .negated .negated).violated = .negated ∧
    (art5FairCompetitionReview.expected .established .negated).dutyApplies = .established := by
  decide

theorem art5_unknown_boundaries :
    (art5FairCompetitionReview.expected .established .undetermined).violated = .undetermined ∧
    (art5FairCompetitionReview.expected .undetermined .negated).violated = .undetermined ∧
    (art5FairCompetitionReview.expected .undetermined .established).violated = .negated ∧
    (art5FairCompetitionReview.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第7条：具有市场支配地位的经营者不得滥用市场支配地位，排除、限制竞争。 -/
@[legal_model] def art7DominanceAbuse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_041", "2022-08-01", 7, "1"⟩,
       "具有市场支配地位的经营者，不得滥用市场支配地位，排除、限制竞争。"⟩
     methods := [.literal]
     conclusion := "具有市场支配地位（`dominantOperator`）、滥用市场支配地位（`abusesDominance`）且排除、限制竞争（`excludesOrRestrictsCompetition`）均确认时，违反第7条成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第7条禁止具有市场支配地位的经营者滥用市场支配地位、排除限制竞争的行为要件。市场支配地位的认定依第23条、第24条，是否滥用市场支配地位以及是否排除、限制竞争作为外部事实提供；垄断行为的法律责任条款不在本模型展开。"
     externalFacts := [
       "经营者具有市场支配地位",
       "经营者滥用市场支配地位",
       "滥用行为排除、限制竞争"
     ] },
   fun dominantOperator abusesDominance excludesOrRestrictsCompetition =>
     dominantOperator.and (abusesDominance.and excludesOrRestrictsCompetition)⟩

theorem art7_iff (dominantOperator abusesDominance excludesOrRestrictsCompetition : FactStatus) :
    art7DominanceAbuse.expected dominantOperator abusesDominance excludesOrRestrictsCompetition = .established ↔
      dominantOperator = .established ∧ abusesDominance = .established ∧ excludesOrRestrictsCompetition = .established := by
  cases dominantOperator <;> cases abusesDominance <;> cases excludesOrRestrictsCompetition <;> decide

theorem art7_negated_iff (dominantOperator abusesDominance excludesOrRestrictsCompetition : FactStatus) :
    art7DominanceAbuse.expected dominantOperator abusesDominance excludesOrRestrictsCompetition = .negated ↔
      dominantOperator = .negated ∨ abusesDominance = .negated ∨ excludesOrRestrictsCompetition = .negated := by
  cases dominantOperator <;> cases abusesDominance <;> cases excludesOrRestrictsCompetition <;> decide

theorem art7_undetermined_iff (dominantOperator abusesDominance excludesOrRestrictsCompetition : FactStatus) :
    art7DominanceAbuse.expected dominantOperator abusesDominance excludesOrRestrictsCompetition = .undetermined ↔
      dominantOperator ≠ .negated ∧ abusesDominance ≠ .negated ∧ excludesOrRestrictsCompetition ≠ .negated ∧
        (dominantOperator = .undetermined ∨ abusesDominance = .undetermined ∨ excludesOrRestrictsCompetition = .undetermined) := by
  cases dominantOperator <;> cases abusesDominance <;> cases excludesOrRestrictsCompetition <;> decide

theorem art7_boundaries :
    art7DominanceAbuse.expected .established .established .established = .established ∧
    art7DominanceAbuse.expected .established .negated .established = .negated ∧
    art7DominanceAbuse.expected .negated .established .established = .negated ∧
    art7DominanceAbuse.expected .established .established .negated = .negated := by
  decide

theorem art7_unknown_boundaries :
    art7DominanceAbuse.expected .established .undetermined .established = .undetermined ∧
    art7DominanceAbuse.expected .undetermined .established .established = .undetermined ∧
    art7DominanceAbuse.expected .negated .undetermined .undetermined = .negated ∧
    art7DominanceAbuse.expected .undetermined .undetermined .undetermined = .undetermined := by
  decide

/-- 第9条：经营者不得利用数据和算法、技术、资本优势以及平台规则等从事本法禁止的垄断行为。 -/
@[legal_model] def art9DigitalAdvantage :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_041", "2022-08-01", 9, "1"⟩,
       "经营者不得利用数据和算法、技术、资本优势以及平台规则等从事本法禁止的垄断行为。"⟩
     methods := [.literal]
     conclusion := "经营者（`operator`）、利用数据和算法、技术、资本优势以及平台规则等（`usesDataAlgorithmTechCapitalOrPlatformRules`）且从事本法禁止的垄断行为（`commitsProhibitedMonopolisticConduct`）均确认时，违反第9条禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第9条禁止利用数据和算法、技术、资本优势以及平台规则等从事本法禁止的垄断行为。所从事行为是否属于本法禁止的垄断行为、是否利用数据、算法、技术、资本优势或者平台规则，均作为外部事实提供；具体垄断行为的认定与法律责任不在本模型展开。"
     externalFacts := [
       "经营者利用数据和算法、技术、资本优势或者平台规则等",
       "经营者从事本法禁止的垄断行为"
     ] },
   fun operator usesDataAlgorithmTechCapitalOrPlatformRules commitsProhibitedMonopolisticConduct =>
     operator.and (usesDataAlgorithmTechCapitalOrPlatformRules.and commitsProhibitedMonopolisticConduct)⟩

theorem art9_iff (operator usesDataAlgorithmTechCapitalOrPlatformRules commitsProhibitedMonopolisticConduct : FactStatus) :
    art9DigitalAdvantage.expected operator usesDataAlgorithmTechCapitalOrPlatformRules commitsProhibitedMonopolisticConduct = .established ↔
      operator = .established ∧ usesDataAlgorithmTechCapitalOrPlatformRules = .established ∧ commitsProhibitedMonopolisticConduct = .established := by
  cases operator <;> cases usesDataAlgorithmTechCapitalOrPlatformRules <;> cases commitsProhibitedMonopolisticConduct <;> decide

theorem art9_negated_iff (operator usesDataAlgorithmTechCapitalOrPlatformRules commitsProhibitedMonopolisticConduct : FactStatus) :
    art9DigitalAdvantage.expected operator usesDataAlgorithmTechCapitalOrPlatformRules commitsProhibitedMonopolisticConduct = .negated ↔
      operator = .negated ∨ usesDataAlgorithmTechCapitalOrPlatformRules = .negated ∨ commitsProhibitedMonopolisticConduct = .negated := by
  cases operator <;> cases usesDataAlgorithmTechCapitalOrPlatformRules <;> cases commitsProhibitedMonopolisticConduct <;> decide

theorem art9_undetermined_iff (operator usesDataAlgorithmTechCapitalOrPlatformRules commitsProhibitedMonopolisticConduct : FactStatus) :
    art9DigitalAdvantage.expected operator usesDataAlgorithmTechCapitalOrPlatformRules commitsProhibitedMonopolisticConduct = .undetermined ↔
      operator ≠ .negated ∧ usesDataAlgorithmTechCapitalOrPlatformRules ≠ .negated ∧ commitsProhibitedMonopolisticConduct ≠ .negated ∧
        (operator = .undetermined ∨ usesDataAlgorithmTechCapitalOrPlatformRules = .undetermined ∨ commitsProhibitedMonopolisticConduct = .undetermined) := by
  cases operator <;> cases usesDataAlgorithmTechCapitalOrPlatformRules <;> cases commitsProhibitedMonopolisticConduct <;> decide

theorem art9_boundaries :
    art9DigitalAdvantage.expected .established .established .established = .established ∧
    art9DigitalAdvantage.expected .established .negated .established = .negated ∧
    art9DigitalAdvantage.expected .negated .established .established = .negated ∧
    art9DigitalAdvantage.expected .established .established .negated = .negated := by
  decide

theorem art9_unknown_boundaries :
    art9DigitalAdvantage.expected .established .undetermined .established = .undetermined ∧
    art9DigitalAdvantage.expected .undetermined .established .established = .undetermined ∧
    art9DigitalAdvantage.expected .negated .undetermined .undetermined = .negated ∧
    art9DigitalAdvantage.expected .undetermined .undetermined .undetermined = .undetermined := by
  decide

/-- 第17条：禁止具有竞争关系的经营者达成所列横向垄断协议。 -/
@[legal_model] def art17HorizontalAgreement :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_041", "2022-08-01", 17, "1"⟩,
       "禁止具有竞争关系的经营者达成下列垄断协议：（一）固定或者变更商品价格；（二）限制商品的生产数量或者销售数量；（三）分割销售市场或者原材料采购市场；（四）限制购买新技术、新设备或者限制开发新技术、新产品；（五）联合抵制交易；（六）国务院反垄断执法机构认定的其他垄断协议。"⟩
     methods := [.literal]
     conclusion := "具有竞争关系的经营者（`competingOperators`）达成第17条所列垄断协议（`enumeratedHorizontalAgreement`）均确认时，违反第17条禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第17条禁止具有竞争关系的经营者达成所列垄断协议。经营者之间是否具有竞争关系、所达成协议是否属于第17条所列情形（包括国务院反垄断执法机构认定的其他垄断协议）作为外部事实提供；第20条豁免与第56条法律责任不在本模型展开。"
     externalFacts := [
       "经营者之间具有竞争关系",
       "经营者达成第17条所列垄断协议之一"
     ] },
   fun competingOperators enumeratedHorizontalAgreement =>
     competingOperators.and enumeratedHorizontalAgreement⟩

theorem art17_iff (competingOperators enumeratedHorizontalAgreement : FactStatus) :
    art17HorizontalAgreement.expected competingOperators enumeratedHorizontalAgreement = .established ↔
      competingOperators = .established ∧ enumeratedHorizontalAgreement = .established := by
  cases competingOperators <;> cases enumeratedHorizontalAgreement <;> decide

theorem art17_negated_iff (competingOperators enumeratedHorizontalAgreement : FactStatus) :
    art17HorizontalAgreement.expected competingOperators enumeratedHorizontalAgreement = .negated ↔
      competingOperators = .negated ∨ enumeratedHorizontalAgreement = .negated := by
  cases competingOperators <;> cases enumeratedHorizontalAgreement <;> decide

theorem art17_undetermined_iff (competingOperators enumeratedHorizontalAgreement : FactStatus) :
    art17HorizontalAgreement.expected competingOperators enumeratedHorizontalAgreement = .undetermined ↔
      competingOperators ≠ .negated ∧ enumeratedHorizontalAgreement ≠ .negated ∧
        (competingOperators = .undetermined ∨ enumeratedHorizontalAgreement = .undetermined) := by
  cases competingOperators <;> cases enumeratedHorizontalAgreement <;> decide

theorem art17_boundaries :
    art17HorizontalAgreement.expected .established .established = .established ∧
    art17HorizontalAgreement.expected .established .negated = .negated ∧
    art17HorizontalAgreement.expected .negated .established = .negated ∧
    art17HorizontalAgreement.expected .negated .negated = .negated := by
  decide

theorem art17_unknown_boundaries :
    art17HorizontalAgreement.expected .established .undetermined = .undetermined ∧
    art17HorizontalAgreement.expected .undetermined .established = .undetermined ∧
    art17HorizontalAgreement.expected .negated .undetermined = .negated ∧
    art17HorizontalAgreement.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第18条第1款：禁止经营者与交易相对人达成所列纵向垄断协议。 -/
@[legal_model] def art18ResalePriceAgreement :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_041", "2022-08-01", 18, "1"⟩,
       "禁止经营者与交易相对人达成下列垄断协议：（一）固定向第三人转售商品的价格；（二）限定向第三人转售商品的最低价格；（三）国务院反垄断执法机构认定的其他垄断协议。"⟩
     methods := [.literal]
     conclusion := "经营者与交易相对人（`operatorAndCounterparty`）达成第18条第1款所列垄断协议（`enumeratedVerticalAgreement`）均确认时，违反第18条第1款禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第18条第1款禁止经营者与交易相对人达成所列垄断协议。买卖双方是否属于经营者与交易相对人、协议是否属于第18条第1款所列情形作为外部事实提供；第18条第2款对第一项、第二项协议的不予禁止抗辩见 `art18Rebuttal`，第18条第3款市场份额低于规定标准且符合其他条件的不予禁止不在本模型展开。"
     externalFacts := [
       "经营者与交易相对人达成协议",
       "协议属于第18条第1款所列垄断协议之一"
     ] },
   fun operatorAndCounterparty enumeratedVerticalAgreement =>
     operatorAndCounterparty.and enumeratedVerticalAgreement⟩

theorem art18_iff (operatorAndCounterparty enumeratedVerticalAgreement : FactStatus) :
    art18ResalePriceAgreement.expected operatorAndCounterparty enumeratedVerticalAgreement = .established ↔
      operatorAndCounterparty = .established ∧ enumeratedVerticalAgreement = .established := by
  cases operatorAndCounterparty <;> cases enumeratedVerticalAgreement <;> decide

theorem art18_negated_iff (operatorAndCounterparty enumeratedVerticalAgreement : FactStatus) :
    art18ResalePriceAgreement.expected operatorAndCounterparty enumeratedVerticalAgreement = .negated ↔
      operatorAndCounterparty = .negated ∨ enumeratedVerticalAgreement = .negated := by
  cases operatorAndCounterparty <;> cases enumeratedVerticalAgreement <;> decide

theorem art18_undetermined_iff (operatorAndCounterparty enumeratedVerticalAgreement : FactStatus) :
    art18ResalePriceAgreement.expected operatorAndCounterparty enumeratedVerticalAgreement = .undetermined ↔
      operatorAndCounterparty ≠ .negated ∧ enumeratedVerticalAgreement ≠ .negated ∧
        (operatorAndCounterparty = .undetermined ∨ enumeratedVerticalAgreement = .undetermined) := by
  cases operatorAndCounterparty <;> cases enumeratedVerticalAgreement <;> decide

theorem art18_boundaries :
    art18ResalePriceAgreement.expected .established .established = .established ∧
    art18ResalePriceAgreement.expected .established .negated = .negated ∧
    art18ResalePriceAgreement.expected .negated .established = .negated ∧
    art18ResalePriceAgreement.expected .negated .negated = .negated := by
  decide

theorem art18_unknown_boundaries :
    art18ResalePriceAgreement.expected .established .undetermined = .undetermined ∧
    art18ResalePriceAgreement.expected .undetermined .established = .undetermined ∧
    art18ResalePriceAgreement.expected .negated .undetermined = .negated ∧
    art18ResalePriceAgreement.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第18条第2款：固定转售价格、限定最低转售价格协议，经营者证明不具有排除限制竞争效果时不予禁止。 -/
@[legal_model] def art18Rebuttal :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_041", "2022-08-01", 18, "2"⟩,
       "对前款第一项和第二项规定的协议，经营者能够证明其不具有排除、限制竞争效果的，不予禁止。"⟩
     methods := [.literal]
     conclusion := "属于第18条第1款第一项、第二项规定的协议（`listedResalePriceAgreement`）且经营者证明其不具有排除、限制竞争效果（`provesNoCompetitionRestrictionEffect`）均确认时，不予禁止成立；任一明确否定时不予禁止否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第18条第2款对第一项、第二项协议的不予禁止抗辩。协议是否属于固定向第三人转售商品价格或者限定向第三人转售商品最低价格、经营者是否完成不具有排除限制竞争效果的证明，均作为外部事实提供；第18条第3款市场份额低于规定标准且符合其他条件的不予禁止不在本模型展开。"
     externalFacts := [
       "协议属于第18条第1款第一项、第二项规定的协议",
       "经营者证明协议不具有排除、限制竞争效果"
     ] },
   fun listedResalePriceAgreement provesNoCompetitionRestrictionEffect =>
     listedResalePriceAgreement.and provesNoCompetitionRestrictionEffect⟩

theorem art18_rebuttal_iff (listedResalePriceAgreement provesNoCompetitionRestrictionEffect : FactStatus) :
    art18Rebuttal.expected listedResalePriceAgreement provesNoCompetitionRestrictionEffect = .established ↔
      listedResalePriceAgreement = .established ∧ provesNoCompetitionRestrictionEffect = .established := by
  cases listedResalePriceAgreement <;> cases provesNoCompetitionRestrictionEffect <;> decide

theorem art18_rebuttal_negated_iff (listedResalePriceAgreement provesNoCompetitionRestrictionEffect : FactStatus) :
    art18Rebuttal.expected listedResalePriceAgreement provesNoCompetitionRestrictionEffect = .negated ↔
      listedResalePriceAgreement = .negated ∨ provesNoCompetitionRestrictionEffect = .negated := by
  cases listedResalePriceAgreement <;> cases provesNoCompetitionRestrictionEffect <;> decide

theorem art18_rebuttal_undetermined_iff (listedResalePriceAgreement provesNoCompetitionRestrictionEffect : FactStatus) :
    art18Rebuttal.expected listedResalePriceAgreement provesNoCompetitionRestrictionEffect = .undetermined ↔
      listedResalePriceAgreement ≠ .negated ∧ provesNoCompetitionRestrictionEffect ≠ .negated ∧
        (listedResalePriceAgreement = .undetermined ∨ provesNoCompetitionRestrictionEffect = .undetermined) := by
  cases listedResalePriceAgreement <;> cases provesNoCompetitionRestrictionEffect <;> decide

theorem art18_rebuttal_boundaries :
    art18Rebuttal.expected .established .established = .established ∧
    art18Rebuttal.expected .established .negated = .negated ∧
    art18Rebuttal.expected .negated .established = .negated ∧
    art18Rebuttal.expected .negated .negated = .negated := by
  decide

theorem art18_rebuttal_unknown_boundaries :
    art18Rebuttal.expected .established .undetermined = .undetermined ∧
    art18Rebuttal.expected .undetermined .established = .undetermined ∧
    art18Rebuttal.expected .negated .undetermined = .negated ∧
    art18Rebuttal.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第19条：经营者不得组织其他经营者达成垄断协议或者提供实质性帮助。 -/
@[legal_model] def art19OrganizingAgreement :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_041", "2022-08-01", 19, "1"⟩,
       "经营者不得组织其他经营者达成垄断协议或者为其他经营者达成垄断协议提供实质性帮助。"⟩
     methods := [.literal]
     conclusion := "经营者（`operator`）组织其他经营者达成垄断协议（`organizesOthersToConcludeAgreement`）或者为其他经营者达成垄断协议提供实质性帮助（`providesSubstantialAid`）确认时，违反第19条成立；经营者明确否定或者组织、帮助均明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第19条禁止经营者组织其他经营者达成垄断协议或者提供实质性帮助。经营者、组织行为、实质性帮助的具体判断作为外部事实提供；被组织的其他经营者是否实际达成垄断协议以及法律责任条款不在本模型展开。"
     externalFacts := [
       "经营者组织其他经营者达成垄断协议或者为其达成垄断协议提供实质性帮助"
     ] },
   fun operator organizesOthersToConcludeAgreement providesSubstantialAid =>
     operator.and (organizesOthersToConcludeAgreement.or providesSubstantialAid)⟩

theorem art19_iff (operator organizesOthersToConcludeAgreement providesSubstantialAid : FactStatus) :
    art19OrganizingAgreement.expected operator organizesOthersToConcludeAgreement providesSubstantialAid = .established ↔
      operator = .established ∧ (organizesOthersToConcludeAgreement = .established ∨ providesSubstantialAid = .established) := by
  cases operator <;> cases organizesOthersToConcludeAgreement <;> cases providesSubstantialAid <;> decide

theorem art19_negated_iff (operator organizesOthersToConcludeAgreement providesSubstantialAid : FactStatus) :
    art19OrganizingAgreement.expected operator organizesOthersToConcludeAgreement providesSubstantialAid = .negated ↔
      operator = .negated ∨ (organizesOthersToConcludeAgreement = .negated ∧ providesSubstantialAid = .negated) := by
  cases operator <;> cases organizesOthersToConcludeAgreement <;> cases providesSubstantialAid <;> decide

theorem art19_undetermined_iff (operator organizesOthersToConcludeAgreement providesSubstantialAid : FactStatus) :
    art19OrganizingAgreement.expected operator organizesOthersToConcludeAgreement providesSubstantialAid = .undetermined ↔
      operator ≠ .negated ∧ (organizesOthersToConcludeAgreement ≠ .negated ∨ providesSubstantialAid ≠ .negated) ∧
        (operator = .undetermined ∨ (organizesOthersToConcludeAgreement = .undetermined ∧ providesSubstantialAid ≠ .established) ∨ (providesSubstantialAid = .undetermined ∧ organizesOthersToConcludeAgreement ≠ .established)) := by
  cases operator <;> cases organizesOthersToConcludeAgreement <;> cases providesSubstantialAid <;> decide

theorem art19_boundaries :
    art19OrganizingAgreement.expected .established .negated .negated = .negated ∧
    art19OrganizingAgreement.expected .established .established .negated = .established ∧
    art19OrganizingAgreement.expected .negated .established .established = .negated ∧
    art19OrganizingAgreement.expected .established .negated .established = .established := by
  decide

theorem art19_unknown_boundaries :
    art19OrganizingAgreement.expected .established .undetermined .negated = .undetermined ∧
    art19OrganizingAgreement.expected .undetermined .established .negated = .undetermined ∧
    art19OrganizingAgreement.expected .established .undetermined .established = .established ∧
    art19OrganizingAgreement.expected .negated .undetermined .undetermined = .negated := by
  decide

/-- 第20条第1款：经营者证明协议属于法定情形之一时，不适用第17条、第18条第1款、第19条。 -/
@[legal_model] def art20Exemption :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_041", "2022-08-01", 20, "1"⟩,
       "经营者能够证明所达成的协议属于下列情形之一的，不适用本法第十七条、第十八条第一款、第十九条的规定："⟩
     methods := [.literal]
     conclusion := "协议属于第20条第1款所列情形（`agreementWithinEnumeratedPurposes`）且经营者提供证明（`operatorProofProvided`）均确认时，不适用第17条、第18条第1款、第19条成立；任一明确否定时该不适用否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第20条第1款所列七种情形之一时的豁免。协议是否属于为改进技术、研究开发新产品等七种情形之一以及经营者是否完成证明作为外部事实提供；第20条第2款对第一项至第五项情形的附加证明条件见 `art20AdditionalConditions`，法律责任条款不在本模型展开。"
     externalFacts := [
       "协议属于第20条第1款所列七种情形之一",
       "经营者能够证明所达成的协议属于该情形"
     ] },
   fun agreementWithinEnumeratedPurposes operatorProofProvided =>
     agreementWithinEnumeratedPurposes.and operatorProofProvided⟩

theorem art20_iff (agreementWithinEnumeratedPurposes operatorProofProvided : FactStatus) :
    art20Exemption.expected agreementWithinEnumeratedPurposes operatorProofProvided = .established ↔
      agreementWithinEnumeratedPurposes = .established ∧ operatorProofProvided = .established := by
  cases agreementWithinEnumeratedPurposes <;> cases operatorProofProvided <;> decide

theorem art20_negated_iff (agreementWithinEnumeratedPurposes operatorProofProvided : FactStatus) :
    art20Exemption.expected agreementWithinEnumeratedPurposes operatorProofProvided = .negated ↔
      agreementWithinEnumeratedPurposes = .negated ∨ operatorProofProvided = .negated := by
  cases agreementWithinEnumeratedPurposes <;> cases operatorProofProvided <;> decide

theorem art20_undetermined_iff (agreementWithinEnumeratedPurposes operatorProofProvided : FactStatus) :
    art20Exemption.expected agreementWithinEnumeratedPurposes operatorProofProvided = .undetermined ↔
      agreementWithinEnumeratedPurposes ≠ .negated ∧ operatorProofProvided ≠ .negated ∧
        (agreementWithinEnumeratedPurposes = .undetermined ∨ operatorProofProvided = .undetermined) := by
  cases agreementWithinEnumeratedPurposes <;> cases operatorProofProvided <;> decide

theorem art20_boundaries :
    art20Exemption.expected .established .established = .established ∧
    art20Exemption.expected .established .negated = .negated ∧
    art20Exemption.expected .negated .established = .negated ∧
    art20Exemption.expected .negated .negated = .negated := by
  decide

theorem art20_unknown_boundaries :
    art20Exemption.expected .established .undetermined = .undetermined ∧
    art20Exemption.expected .undetermined .established = .undetermined ∧
    art20Exemption.expected .negated .undetermined = .negated ∧
    art20Exemption.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第20条第2款：属于第一项至第五项情形的，还应当证明不会严重限制竞争并使消费者分享利益。 -/
@[legal_model] def art20AdditionalConditions :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_041", "2022-08-01", 20, "2"⟩,
       "属于前款第一项至第五项情形，不适用本法第十七条、第十八条第一款、第十九条规定的，经营者还应当证明所达成的协议不会严重限制相关市场的竞争，并且能够使消费者分享由此产生的利益。"⟩
     methods := [.literal]
     conclusion := "协议属于第20条第1款第一项至第五项情形（`agreementWithinItemsOneToFive`）、不会严重限制相关市场竞争（`doesNotSeriouslyRestrictCompetition`）且能够使消费者分享由此产生的利益（`consumersShareBenefits`）均确认时，第20条第2款附加证明条件成立；任一明确否定时条件否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第20条第2款对第一项至第五项情形附加的两项证明条件。协议是否属于第一项至第五项情形、是否严重限制相关市场竞争以及消费者能否分享利益作为外部事实提供；第六项、第七项情形不适用附加条件，不在本模型判断。"
     externalFacts := [
       "协议属于第20条第1款第一项至第五项情形之一",
       "协议不会严重限制相关市场的竞争",
       "协议能够使消费者分享由此产生的利益"
     ] },
   fun agreementWithinItemsOneToFive doesNotSeriouslyRestrictCompetition consumersShareBenefits =>
     agreementWithinItemsOneToFive.and (doesNotSeriouslyRestrictCompetition.and consumersShareBenefits)⟩

theorem art20_conditions_iff (agreementWithinItemsOneToFive doesNotSeriouslyRestrictCompetition consumersShareBenefits : FactStatus) :
    art20AdditionalConditions.expected agreementWithinItemsOneToFive doesNotSeriouslyRestrictCompetition consumersShareBenefits = .established ↔
      agreementWithinItemsOneToFive = .established ∧ doesNotSeriouslyRestrictCompetition = .established ∧ consumersShareBenefits = .established := by
  cases agreementWithinItemsOneToFive <;> cases doesNotSeriouslyRestrictCompetition <;> cases consumersShareBenefits <;> decide

theorem art20_conditions_negated_iff (agreementWithinItemsOneToFive doesNotSeriouslyRestrictCompetition consumersShareBenefits : FactStatus) :
    art20AdditionalConditions.expected agreementWithinItemsOneToFive doesNotSeriouslyRestrictCompetition consumersShareBenefits = .negated ↔
      agreementWithinItemsOneToFive = .negated ∨ doesNotSeriouslyRestrictCompetition = .negated ∨ consumersShareBenefits = .negated := by
  cases agreementWithinItemsOneToFive <;> cases doesNotSeriouslyRestrictCompetition <;> cases consumersShareBenefits <;> decide

theorem art20_conditions_undetermined_iff (agreementWithinItemsOneToFive doesNotSeriouslyRestrictCompetition consumersShareBenefits : FactStatus) :
    art20AdditionalConditions.expected agreementWithinItemsOneToFive doesNotSeriouslyRestrictCompetition consumersShareBenefits = .undetermined ↔
      agreementWithinItemsOneToFive ≠ .negated ∧ doesNotSeriouslyRestrictCompetition ≠ .negated ∧ consumersShareBenefits ≠ .negated ∧
        (agreementWithinItemsOneToFive = .undetermined ∨ doesNotSeriouslyRestrictCompetition = .undetermined ∨ consumersShareBenefits = .undetermined) := by
  cases agreementWithinItemsOneToFive <;> cases doesNotSeriouslyRestrictCompetition <;> cases consumersShareBenefits <;> decide

theorem art20_conditions_boundaries :
    art20AdditionalConditions.expected .established .established .established = .established ∧
    art20AdditionalConditions.expected .established .negated .established = .negated ∧
    art20AdditionalConditions.expected .negated .established .established = .negated ∧
    art20AdditionalConditions.expected .established .established .negated = .negated := by
  decide

theorem art20_conditions_unknown_boundaries :
    art20AdditionalConditions.expected .established .undetermined .established = .undetermined ∧
    art20AdditionalConditions.expected .undetermined .established .established = .undetermined ∧
    art20AdditionalConditions.expected .negated .undetermined .undetermined = .negated ∧
    art20AdditionalConditions.expected .undetermined .undetermined .undetermined = .undetermined := by
  decide

/-- 第21条：行业协会不得组织本行业经营者从事本章禁止的垄断行为。 -/
@[legal_model] def art21IndustryAssociation :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_041", "2022-08-01", 21, "1"⟩,
       "行业协会不得组织本行业的经营者从事本章禁止的垄断行为。"⟩
     methods := [.literal]
     conclusion := "行业协会（`industryAssociation`）组织本行业的经营者从事本章禁止的垄断行为（`organizesMembersProhibitedConduct`）均确认时，违反第21条成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第21条禁止行业协会组织本行业经营者从事本章禁止的垄断行为。主体是否为行业协会、是否组织本行业经营者以及所组织行为是否属于本章禁止的垄断行为作为外部事实提供；行业协会的其他职责和法律责任不在本模型展开。"
     externalFacts := [
       "主体为行业协会",
       "行业协会组织本行业的经营者从事本章禁止的垄断行为"
     ] },
   fun industryAssociation organizesMembersProhibitedConduct =>
     industryAssociation.and organizesMembersProhibitedConduct⟩

theorem art21_iff (industryAssociation organizesMembersProhibitedConduct : FactStatus) :
    art21IndustryAssociation.expected industryAssociation organizesMembersProhibitedConduct = .established ↔
      industryAssociation = .established ∧ organizesMembersProhibitedConduct = .established := by
  cases industryAssociation <;> cases organizesMembersProhibitedConduct <;> decide

theorem art21_negated_iff (industryAssociation organizesMembersProhibitedConduct : FactStatus) :
    art21IndustryAssociation.expected industryAssociation organizesMembersProhibitedConduct = .negated ↔
      industryAssociation = .negated ∨ organizesMembersProhibitedConduct = .negated := by
  cases industryAssociation <;> cases organizesMembersProhibitedConduct <;> decide

theorem art21_undetermined_iff (industryAssociation organizesMembersProhibitedConduct : FactStatus) :
    art21IndustryAssociation.expected industryAssociation organizesMembersProhibitedConduct = .undetermined ↔
      industryAssociation ≠ .negated ∧ organizesMembersProhibitedConduct ≠ .negated ∧
        (industryAssociation = .undetermined ∨ organizesMembersProhibitedConduct = .undetermined) := by
  cases industryAssociation <;> cases organizesMembersProhibitedConduct <;> decide

theorem art21_boundaries :
    art21IndustryAssociation.expected .established .established = .established ∧
    art21IndustryAssociation.expected .established .negated = .negated ∧
    art21IndustryAssociation.expected .negated .established = .negated ∧
    art21IndustryAssociation.expected .negated .negated = .negated := by
  decide

theorem art21_unknown_boundaries :
    art21IndustryAssociation.expected .established .undetermined = .undetermined ∧
    art21IndustryAssociation.expected .undetermined .established = .undetermined ∧
    art21IndustryAssociation.expected .negated .undetermined = .negated ∧
    art21IndustryAssociation.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第22条第1款：禁止具有市场支配地位的经营者从事所列滥用市场支配地位行为。 -/
@[legal_model] def art22AbuseOfDominance :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_041", "2022-08-01", 22, "1"⟩,
       "禁止具有市场支配地位的经营者从事下列滥用市场支配地位的行为："⟩
     methods := [.literal]
     conclusion := "具有市场支配地位（`dominantOperator`）且从事第22条第1款所列滥用市场支配地位行为（`enumeratedAbuseConduct`）均确认时，违反第22条第1款禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第22条第1款禁止具有市场支配地位的经营者从事所列滥用市场支配地位行为。市场支配地位的认定依第23条、第24条，所从事行为是否属于第22条第1款所列七项情形作为外部事实提供；第22条第2款利用数据和算法、技术以及平台规则的滥用见 `art22DigitalAbuse`，第22条第3款市场支配地位定义及法律责任不在本模型展开。"
     externalFacts := [
       "经营者具有市场支配地位",
       "经营者从事第22条第1款所列滥用市场支配地位行为之一"
     ] },
   fun dominantOperator enumeratedAbuseConduct =>
     dominantOperator.and enumeratedAbuseConduct⟩

theorem art22_iff (dominantOperator enumeratedAbuseConduct : FactStatus) :
    art22AbuseOfDominance.expected dominantOperator enumeratedAbuseConduct = .established ↔
      dominantOperator = .established ∧ enumeratedAbuseConduct = .established := by
  cases dominantOperator <;> cases enumeratedAbuseConduct <;> decide

theorem art22_negated_iff (dominantOperator enumeratedAbuseConduct : FactStatus) :
    art22AbuseOfDominance.expected dominantOperator enumeratedAbuseConduct = .negated ↔
      dominantOperator = .negated ∨ enumeratedAbuseConduct = .negated := by
  cases dominantOperator <;> cases enumeratedAbuseConduct <;> decide

theorem art22_undetermined_iff (dominantOperator enumeratedAbuseConduct : FactStatus) :
    art22AbuseOfDominance.expected dominantOperator enumeratedAbuseConduct = .undetermined ↔
      dominantOperator ≠ .negated ∧ enumeratedAbuseConduct ≠ .negated ∧
        (dominantOperator = .undetermined ∨ enumeratedAbuseConduct = .undetermined) := by
  cases dominantOperator <;> cases enumeratedAbuseConduct <;> decide

theorem art22_boundaries :
    art22AbuseOfDominance.expected .established .established = .established ∧
    art22AbuseOfDominance.expected .established .negated = .negated ∧
    art22AbuseOfDominance.expected .negated .established = .negated ∧
    art22AbuseOfDominance.expected .negated .negated = .negated := by
  decide

theorem art22_unknown_boundaries :
    art22AbuseOfDominance.expected .established .undetermined = .undetermined ∧
    art22AbuseOfDominance.expected .undetermined .established = .undetermined ∧
    art22AbuseOfDominance.expected .negated .undetermined = .negated ∧
    art22AbuseOfDominance.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第22条第2款：具有市场支配地位的经营者不得利用数据、算法、技术和平台规则从事前款滥用行为。 -/
@[legal_model] def art22DigitalAbuse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_041", "2022-08-01", 22, "2"⟩,
       "具有市场支配地位的经营者不得利用数据和算法、技术以及平台规则等从事前款规定的滥用市场支配地位的行为。"⟩
     methods := [.literal]
     conclusion := "具有市场支配地位（`dominantOperator`）、利用数据和算法、技术以及平台规则等（`usesDataAlgorithmTechPlatformRules`）且从事第22条第1款规定的滥用市场支配地位行为（`commitsParagraphOneAbuse`）均确认时，违反第22条第2款成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第22条第2款禁止具有市场支配地位的经营者利用数据和算法、技术以及平台规则等从事前款规定的滥用行为。是否利用数据、算法、技术或者平台规则，以及所从事行为是否属于第22条第1款规定的滥用市场支配地位行为，均作为外部事实提供；第22条第1款与第3款不在本模型重复展开。"
     externalFacts := [
       "经营者具有市场支配地位",
       "经营者利用数据和算法、技术或者平台规则等",
       "经营者从事第22条第1款规定的滥用市场支配地位行为"
     ] },
   fun dominantOperator usesDataAlgorithmTechPlatformRules commitsParagraphOneAbuse =>
     dominantOperator.and (usesDataAlgorithmTechPlatformRules.and commitsParagraphOneAbuse)⟩

theorem art22_digital_iff (dominantOperator usesDataAlgorithmTechPlatformRules commitsParagraphOneAbuse : FactStatus) :
    art22DigitalAbuse.expected dominantOperator usesDataAlgorithmTechPlatformRules commitsParagraphOneAbuse = .established ↔
      dominantOperator = .established ∧ usesDataAlgorithmTechPlatformRules = .established ∧ commitsParagraphOneAbuse = .established := by
  cases dominantOperator <;> cases usesDataAlgorithmTechPlatformRules <;> cases commitsParagraphOneAbuse <;> decide

theorem art22_digital_negated_iff (dominantOperator usesDataAlgorithmTechPlatformRules commitsParagraphOneAbuse : FactStatus) :
    art22DigitalAbuse.expected dominantOperator usesDataAlgorithmTechPlatformRules commitsParagraphOneAbuse = .negated ↔
      dominantOperator = .negated ∨ usesDataAlgorithmTechPlatformRules = .negated ∨ commitsParagraphOneAbuse = .negated := by
  cases dominantOperator <;> cases usesDataAlgorithmTechPlatformRules <;> cases commitsParagraphOneAbuse <;> decide

theorem art22_digital_undetermined_iff (dominantOperator usesDataAlgorithmTechPlatformRules commitsParagraphOneAbuse : FactStatus) :
    art22DigitalAbuse.expected dominantOperator usesDataAlgorithmTechPlatformRules commitsParagraphOneAbuse = .undetermined ↔
      dominantOperator ≠ .negated ∧ usesDataAlgorithmTechPlatformRules ≠ .negated ∧ commitsParagraphOneAbuse ≠ .negated ∧
        (dominantOperator = .undetermined ∨ usesDataAlgorithmTechPlatformRules = .undetermined ∨ commitsParagraphOneAbuse = .undetermined) := by
  cases dominantOperator <;> cases usesDataAlgorithmTechPlatformRules <;> cases commitsParagraphOneAbuse <;> decide

theorem art22_digital_boundaries :
    art22DigitalAbuse.expected .established .established .established = .established ∧
    art22DigitalAbuse.expected .established .negated .established = .negated ∧
    art22DigitalAbuse.expected .negated .established .established = .negated ∧
    art22DigitalAbuse.expected .established .established .negated = .negated := by
  decide

theorem art22_digital_unknown_boundaries :
    art22DigitalAbuse.expected .established .undetermined .established = .undetermined ∧
    art22DigitalAbuse.expected .undetermined .established .established = .undetermined ∧
    art22DigitalAbuse.expected .negated .undetermined .undetermined = .negated ∧
    art22DigitalAbuse.expected .undetermined .undetermined .undetermined = .undetermined := by
  decide

/-- 第27条：经营者集中符合法定股权或者资产结构情形之一的，可以不向国务院反垄断执法机构申报。 -/
@[legal_model] def art27FilingExemption :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_041", "2022-08-01", 27, "1"⟩,
       "经营者集中有下列情形之一的，可以不向国务院反垄断执法机构申报：（一）参与集中的一个经营者拥有其他每个经营者百分之五十以上有表决权的股份或者资产的；（二）参与集中的每个经营者百分之五十以上有表决权的股份或者资产被同一个未参与集中的经营者拥有的。"⟩
     methods := [.literal]
     conclusion := "参与集中的一个经营者拥有其他每个经营者百分之五十以上有表决权的股份或者资产（`oneParticipantHoldsMajorityInOthers`），或者参与集中的每个经营者百分之五十以上有表决权的股份或者资产被同一个未参与集中的经营者拥有（`commonOutsideHolderControlsAll`）时，可以不向国务院反垄断执法机构申报成立；两者均明确否定时不申报否定；均无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第27条经营者集中可以不申报的两种股权或者资产结构。参与集中的经营者范围、持股或者资产比例是否达到百分之五十以上、是否被同一个未参与集中的经营者拥有，均作为外部事实提供；百分之五十的数值由 `art27MajorityThresholdPercent` 固定；第26条申报标准与第28条申报文件不在本模型展开。"
     externalFacts := [
       "参与集中的一个经营者拥有其他每个经营者百分之五十以上有表决权的股份或者资产",
       "参与集中的每个经营者百分之五十以上有表决权的股份或者资产被同一个未参与集中的经营者拥有"
     ] },
   fun oneParticipantHoldsMajorityInOthers commonOutsideHolderControlsAll =>
     oneParticipantHoldsMajorityInOthers.or commonOutsideHolderControlsAll⟩

theorem art27_iff (oneParticipantHoldsMajorityInOthers commonOutsideHolderControlsAll : FactStatus) :
    art27FilingExemption.expected oneParticipantHoldsMajorityInOthers commonOutsideHolderControlsAll = .established ↔
      oneParticipantHoldsMajorityInOthers = .established ∨ commonOutsideHolderControlsAll = .established := by
  cases oneParticipantHoldsMajorityInOthers <;> cases commonOutsideHolderControlsAll <;> decide

theorem art27_negated_iff (oneParticipantHoldsMajorityInOthers commonOutsideHolderControlsAll : FactStatus) :
    art27FilingExemption.expected oneParticipantHoldsMajorityInOthers commonOutsideHolderControlsAll = .negated ↔
      oneParticipantHoldsMajorityInOthers = .negated ∧ commonOutsideHolderControlsAll = .negated := by
  cases oneParticipantHoldsMajorityInOthers <;> cases commonOutsideHolderControlsAll <;> decide

theorem art27_undetermined_iff (oneParticipantHoldsMajorityInOthers commonOutsideHolderControlsAll : FactStatus) :
    art27FilingExemption.expected oneParticipantHoldsMajorityInOthers commonOutsideHolderControlsAll = .undetermined ↔
      oneParticipantHoldsMajorityInOthers ≠ .established ∧ commonOutsideHolderControlsAll ≠ .established ∧
        (oneParticipantHoldsMajorityInOthers = .undetermined ∨ commonOutsideHolderControlsAll = .undetermined) := by
  cases oneParticipantHoldsMajorityInOthers <;> cases commonOutsideHolderControlsAll <;> decide

theorem art27_boundaries :
    art27FilingExemption.expected .established .established = .established ∧
    art27FilingExemption.expected .established .negated = .established ∧
    art27FilingExemption.expected .negated .established = .established ∧
    art27FilingExemption.expected .negated .negated = .negated := by
  decide

theorem art27_unknown_boundaries :
    art27FilingExemption.expected .established .undetermined = .established ∧
    art27FilingExemption.expected .undetermined .established = .established ∧
    art27FilingExemption.expected .negated .undetermined = .undetermined ∧
    art27FilingExemption.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第29条：申报文件、资料不完备时的补交义务、违反与视为未申报。 -/
@[legal_model] structure Art29Outcome where
  /-- 在国务院反垄断执法机构规定期限内补交文件、资料的义务成立。 -/
  dutyApplies : FactStatus
  /-- 文件、资料不完备而逾期未补交。 -/
  violated : FactStatus
  /-- 逾期未补交文件、资料视为未申报。 -/
  deemedNotFiled : FactStatus

@[legal_model] def art29IncompleteFiling :
    LegalModel (FactStatus → FactStatus → Art29Outcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_041", "2022-08-01", 29, "1"⟩,
       "经营者提交的文件、资料不完备的，应当在国务院反垄断执法机构规定的期限内补交文件、资料。经营者逾期未补交文件、资料的，视为未申报。"⟩
     methods := [.literal]
     conclusion := "经营者提交的文件、资料不完备（`incompleteDocuments`）时，在国务院反垄断执法机构规定期限内补交文件、资料的义务（`dutyApplies`）成立；义务成立而未在规定期限内补交（`supplementedWithinPeriod` 明确否定）时违反（`violated`）成立，同一情形下视为未申报（`deemedNotFiled`）成立；义务成立而是否补交未定时未定。"
     scopeNote := "只核第29条文件、资料不完备时的补交义务、逾期未补交的违反与视为未申报。文件、资料是否完备、国务院反垄断执法机构规定的期限以及是否在期限内补交，均作为外部事实提供；视为未申报后的申报处理与法律责任不在本模型展开。"
     externalFacts := [
       "经营者提交的文件、资料不完备",
       "经营者未在国务院反垄断执法机构规定的期限内补交文件、资料"
     ] },
   fun incompleteDocuments supplementedWithinPeriod =>
     { dutyApplies := incompleteDocuments
       violated := incompleteDocuments.and supplementedWithinPeriod.not
       deemedNotFiled := incompleteDocuments.and supplementedWithinPeriod.not }⟩

theorem art29_duty_iff (incompleteDocuments supplementedWithinPeriod : FactStatus) :
    (art29IncompleteFiling.expected incompleteDocuments supplementedWithinPeriod).dutyApplies = .established ↔
      incompleteDocuments = .established := by
  cases incompleteDocuments <;> cases supplementedWithinPeriod <;> decide

theorem art29_duty_negated_iff (incompleteDocuments supplementedWithinPeriod : FactStatus) :
    (art29IncompleteFiling.expected incompleteDocuments supplementedWithinPeriod).dutyApplies = .negated ↔
      incompleteDocuments = .negated := by
  cases incompleteDocuments <;> cases supplementedWithinPeriod <;> decide

theorem art29_duty_undetermined_iff (incompleteDocuments supplementedWithinPeriod : FactStatus) :
    (art29IncompleteFiling.expected incompleteDocuments supplementedWithinPeriod).dutyApplies = .undetermined ↔
      incompleteDocuments = .undetermined := by
  cases incompleteDocuments <;> cases supplementedWithinPeriod <;> decide

theorem art29_violation_iff (incompleteDocuments supplementedWithinPeriod : FactStatus) :
    (art29IncompleteFiling.expected incompleteDocuments supplementedWithinPeriod).violated = .established ↔
      incompleteDocuments = .established ∧ supplementedWithinPeriod = .negated := by
  cases incompleteDocuments <;> cases supplementedWithinPeriod <;> decide

theorem art29_violation_negated_iff (incompleteDocuments supplementedWithinPeriod : FactStatus) :
    (art29IncompleteFiling.expected incompleteDocuments supplementedWithinPeriod).violated = .negated ↔
      incompleteDocuments = .negated ∨ supplementedWithinPeriod = .established := by
  cases incompleteDocuments <;> cases supplementedWithinPeriod <;> decide

theorem art29_violation_undetermined_iff (incompleteDocuments supplementedWithinPeriod : FactStatus) :
    (art29IncompleteFiling.expected incompleteDocuments supplementedWithinPeriod).violated = .undetermined ↔
      incompleteDocuments ≠ .negated ∧ supplementedWithinPeriod ≠ .established ∧
        (incompleteDocuments = .undetermined ∨ supplementedWithinPeriod = .undetermined) := by
  cases incompleteDocuments <;> cases supplementedWithinPeriod <;> decide

theorem art29_deemed_iff (incompleteDocuments supplementedWithinPeriod : FactStatus) :
    (art29IncompleteFiling.expected incompleteDocuments supplementedWithinPeriod).deemedNotFiled = .established ↔
      incompleteDocuments = .established ∧ supplementedWithinPeriod = .negated := by
  cases incompleteDocuments <;> cases supplementedWithinPeriod <;> decide

theorem art29_deemed_negated_iff (incompleteDocuments supplementedWithinPeriod : FactStatus) :
    (art29IncompleteFiling.expected incompleteDocuments supplementedWithinPeriod).deemedNotFiled = .negated ↔
      incompleteDocuments = .negated ∨ supplementedWithinPeriod = .established := by
  cases incompleteDocuments <;> cases supplementedWithinPeriod <;> decide

theorem art29_deemed_undetermined_iff (incompleteDocuments supplementedWithinPeriod : FactStatus) :
    (art29IncompleteFiling.expected incompleteDocuments supplementedWithinPeriod).deemedNotFiled = .undetermined ↔
      incompleteDocuments ≠ .negated ∧ supplementedWithinPeriod ≠ .established ∧
        (incompleteDocuments = .undetermined ∨ supplementedWithinPeriod = .undetermined) := by
  cases incompleteDocuments <;> cases supplementedWithinPeriod <;> decide

theorem art29_boundaries :
    (art29IncompleteFiling.expected .established .negated).violated = .established ∧
    (art29IncompleteFiling.expected .established .established).violated = .negated ∧
    (art29IncompleteFiling.expected .negated .negated).violated = .negated ∧
    (art29IncompleteFiling.expected .established .negated).deemedNotFiled = .established ∧
    (art29IncompleteFiling.expected .established .negated).dutyApplies = .established := by
  decide

theorem art29_unknown_boundaries :
    (art29IncompleteFiling.expected .established .undetermined).violated = .undetermined ∧
    (art29IncompleteFiling.expected .undetermined .negated).violated = .undetermined ∧
    (art29IncompleteFiling.expected .undetermined .established).violated = .negated ∧
    (art29IncompleteFiling.expected .established .undetermined).deemedNotFiled = .undetermined ∧
    (art29IncompleteFiling.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第30条第1款：国务院反垄断执法机构三十日内初步审查并书面通知的义务与违反。 -/
@[legal_model] structure Art30ReviewOutcome where
  /-- 自收到符合第28条规定的文件、资料之日起三十日内进行初步审查、作出决定并书面通知的义务成立。 -/
  dutyApplies : FactStatus
  /-- 收到符合规定的申报文件、资料而未在三十日内完成初步审查、作出决定并书面通知。 -/
  violated : FactStatus

@[legal_model] def art30InitialReview :
    LegalModel (FactStatus → FactStatus → Art30ReviewOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_041", "2022-08-01", 30, "1"⟩,
       "国务院反垄断执法机构应当自收到经营者提交的符合本法第二十八条规定的文件、资料之日起三十日内，对申报的经营者集中进行初步审查，作出是否实施进一步审查的决定，并书面通知经营者。国务院反垄断执法机构作出决定前，经营者不得实施集中。"⟩
     methods := [.literal]
     conclusion := "收到经营者提交的符合第28条规定的文件、资料（`qualifyingFilingReceived`）时，自收到之日起三十日内进行初步审查、作出是否实施进一步审查的决定并书面通知经营者的义务（`dutyApplies`）成立；义务成立而未在三十日内完成初步审查、决定并书面通知（`decisionAndWrittenNoticeWithinThirtyDays` 明确否定）时违反（`violated`）成立；义务成立而是否完成未定时未定。"
     scopeNote := "只核第30条第1款初步审查、决定与书面通知的期限义务。收到符合第28条规定的文件、资料的事实以及是否在三十日内完成初步审查、作出决定并书面通知，均作为外部事实提供；三十日的数值由 `art30InitialReviewDays` 固定；第30条第1款后句经营者不得在决定前实施集中见 `art30PrematureConcentration`，第30条第2款逾期未决定可以实施集中不在本模型展开。"
     externalFacts := [
       "国务院反垄断执法机构收到经营者提交的符合第28条规定的文件、资料",
       "自收到之日起三十日内完成初步审查、作出是否实施进一步审查的决定并书面通知经营者"
     ] },
   fun qualifyingFilingReceived decisionAndWrittenNoticeWithinThirtyDays =>
     { dutyApplies := qualifyingFilingReceived
       violated := qualifyingFilingReceived.and decisionAndWrittenNoticeWithinThirtyDays.not }⟩

theorem art30_duty_iff (qualifyingFilingReceived decisionAndWrittenNoticeWithinThirtyDays : FactStatus) :
    (art30InitialReview.expected qualifyingFilingReceived decisionAndWrittenNoticeWithinThirtyDays).dutyApplies = .established ↔
      qualifyingFilingReceived = .established := by
  cases qualifyingFilingReceived <;> cases decisionAndWrittenNoticeWithinThirtyDays <;> decide

theorem art30_duty_negated_iff (qualifyingFilingReceived decisionAndWrittenNoticeWithinThirtyDays : FactStatus) :
    (art30InitialReview.expected qualifyingFilingReceived decisionAndWrittenNoticeWithinThirtyDays).dutyApplies = .negated ↔
      qualifyingFilingReceived = .negated := by
  cases qualifyingFilingReceived <;> cases decisionAndWrittenNoticeWithinThirtyDays <;> decide

theorem art30_duty_undetermined_iff (qualifyingFilingReceived decisionAndWrittenNoticeWithinThirtyDays : FactStatus) :
    (art30InitialReview.expected qualifyingFilingReceived decisionAndWrittenNoticeWithinThirtyDays).dutyApplies = .undetermined ↔
      qualifyingFilingReceived = .undetermined := by
  cases qualifyingFilingReceived <;> cases decisionAndWrittenNoticeWithinThirtyDays <;> decide

theorem art30_violation_iff (qualifyingFilingReceived decisionAndWrittenNoticeWithinThirtyDays : FactStatus) :
    (art30InitialReview.expected qualifyingFilingReceived decisionAndWrittenNoticeWithinThirtyDays).violated = .established ↔
      qualifyingFilingReceived = .established ∧ decisionAndWrittenNoticeWithinThirtyDays = .negated := by
  cases qualifyingFilingReceived <;> cases decisionAndWrittenNoticeWithinThirtyDays <;> decide

theorem art30_violation_negated_iff (qualifyingFilingReceived decisionAndWrittenNoticeWithinThirtyDays : FactStatus) :
    (art30InitialReview.expected qualifyingFilingReceived decisionAndWrittenNoticeWithinThirtyDays).violated = .negated ↔
      qualifyingFilingReceived = .negated ∨ decisionAndWrittenNoticeWithinThirtyDays = .established := by
  cases qualifyingFilingReceived <;> cases decisionAndWrittenNoticeWithinThirtyDays <;> decide

theorem art30_violation_undetermined_iff (qualifyingFilingReceived decisionAndWrittenNoticeWithinThirtyDays : FactStatus) :
    (art30InitialReview.expected qualifyingFilingReceived decisionAndWrittenNoticeWithinThirtyDays).violated = .undetermined ↔
      qualifyingFilingReceived ≠ .negated ∧ decisionAndWrittenNoticeWithinThirtyDays ≠ .established ∧
        (qualifyingFilingReceived = .undetermined ∨ decisionAndWrittenNoticeWithinThirtyDays = .undetermined) := by
  cases qualifyingFilingReceived <;> cases decisionAndWrittenNoticeWithinThirtyDays <;> decide

theorem art30_boundaries :
    (art30InitialReview.expected .established .negated).violated = .established ∧
    (art30InitialReview.expected .established .established).violated = .negated ∧
    (art30InitialReview.expected .negated .negated).violated = .negated ∧
    (art30InitialReview.expected .established .negated).dutyApplies = .established := by
  decide

theorem art30_unknown_boundaries :
    (art30InitialReview.expected .established .undetermined).violated = .undetermined ∧
    (art30InitialReview.expected .undetermined .negated).violated = .undetermined ∧
    (art30InitialReview.expected .undetermined .established).violated = .negated ∧
    (art30InitialReview.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第30条第1款：国务院反垄断执法机构作出决定前，经营者不得实施集中。 -/
@[legal_model] def art30PrematureConcentration :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_041", "2022-08-01", 30, "1"⟩,
       "国务院反垄断执法机构作出决定前，经营者不得实施集中。"⟩
     methods := [.literal]
     conclusion := "已收到符合规定的申报文件、资料（`qualifyingFilingReceived`）、国务院反垄断执法机构尚未作出决定（`decisionNotYetMade`）且经营者实施集中（`implementsConcentration`）均确认时，违反第30条第1款禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第30条第1款后句国务院反垄断执法机构作出决定前经营者不得实施集中。申报文件、资料是否符合规定、是否已作出决定以及是否实施集中作为外部事实提供；第30条第2款国务院反垄断执法机构作出不实施进一步审查决定或者逾期未作出决定时经营者可以实施集中的情形不在本模型展开。"
     externalFacts := [
       "国务院反垄断执法机构收到符合第28条规定的文件、资料",
       "国务院反垄断执法机构尚未作出决定",
       "经营者实施集中"
     ] },
   fun qualifyingFilingReceived decisionNotYetMade implementsConcentration =>
     qualifyingFilingReceived.and (decisionNotYetMade.and implementsConcentration)⟩

theorem art30_premature_iff (qualifyingFilingReceived decisionNotYetMade implementsConcentration : FactStatus) :
    art30PrematureConcentration.expected qualifyingFilingReceived decisionNotYetMade implementsConcentration = .established ↔
      qualifyingFilingReceived = .established ∧ decisionNotYetMade = .established ∧ implementsConcentration = .established := by
  cases qualifyingFilingReceived <;> cases decisionNotYetMade <;> cases implementsConcentration <;> decide

theorem art30_premature_negated_iff (qualifyingFilingReceived decisionNotYetMade implementsConcentration : FactStatus) :
    art30PrematureConcentration.expected qualifyingFilingReceived decisionNotYetMade implementsConcentration = .negated ↔
      qualifyingFilingReceived = .negated ∨ decisionNotYetMade = .negated ∨ implementsConcentration = .negated := by
  cases qualifyingFilingReceived <;> cases decisionNotYetMade <;> cases implementsConcentration <;> decide

theorem art30_premature_undetermined_iff (qualifyingFilingReceived decisionNotYetMade implementsConcentration : FactStatus) :
    art30PrematureConcentration.expected qualifyingFilingReceived decisionNotYetMade implementsConcentration = .undetermined ↔
      qualifyingFilingReceived ≠ .negated ∧ decisionNotYetMade ≠ .negated ∧ implementsConcentration ≠ .negated ∧
        (qualifyingFilingReceived = .undetermined ∨ decisionNotYetMade = .undetermined ∨ implementsConcentration = .undetermined) := by
  cases qualifyingFilingReceived <;> cases decisionNotYetMade <;> cases implementsConcentration <;> decide

theorem art30_premature_boundaries :
    art30PrematureConcentration.expected .established .established .established = .established ∧
    art30PrematureConcentration.expected .established .negated .established = .negated ∧
    art30PrematureConcentration.expected .negated .established .established = .negated ∧
    art30PrematureConcentration.expected .established .established .negated = .negated := by
  decide

theorem art30_premature_unknown_boundaries :
    art30PrematureConcentration.expected .established .undetermined .established = .undetermined ∧
    art30PrematureConcentration.expected .undetermined .established .established = .undetermined ∧
    art30PrematureConcentration.expected .negated .undetermined .undetermined = .negated ∧
    art30PrematureConcentration.expected .undetermined .undetermined .undetermined = .undetermined := by
  decide

/-- 第27条可以不申报情形中有表决权股份或者资产的比例门槛：百分之五十。 -/
@[legal_auxiliary "第27条可以不申报情形中有表决权股份或者资产的比例门槛为百分之五十"]
def art27MajorityThresholdPercent : Nat := 50

/-- 第30条初步审查期限：三十日。 -/
@[legal_auxiliary "第30条初步审查期限为三十日"]
def art30InitialReviewDays : Nat := 30

theorem art27_threshold_literal :
    art27MajorityThresholdPercent = 50 ∧
      art27FilingExemption.expected .established .negated = .established := by
  decide

theorem art30_initial_review_days_literal :
    art30InitialReviewDays = 30 ∧
      (art30InitialReview.expected .established .negated).violated = .established := by
  decide

end CnLaw.Semantics.Economic.AntiMonopoly.ConductAndFiling
