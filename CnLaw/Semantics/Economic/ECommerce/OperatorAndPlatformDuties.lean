import CnLaw.Kernel.LegalModel.Attributes

/-!
# 电子商务法：电子商务经营者与平台经营者的公示、报送、处置与安全义务

《中华人民共和国电子商务法》（`cn_05_052`，2019-01-01 施行）第15条、第16条、第17条、
第24条、第27条、第28条、第29条、第30条、第33条、第35条、第36条、第37条的语义模型。
每个模型只覆盖条文的一个义务、禁止结构，三态取值采用强 Kleene 逻辑，具体边界由定理逐格锁定。
-/

namespace CnLaw.Semantics.Economic.ECommerce.OperatorAndPlatformDuties

open CnLaw CnLaw.Organization

/-- 第15条第1款：电子商务经营者在首页显著位置持续公示营业执照、行政许可等信息或者链接标识的义务与违反。 -/
@[legal_model] structure Art15PublicityOutcome where
  /-- 电子商务经营者持续公示营业执照、行政许可等信息或者链接标识的义务成立。 -/
  dutyApplies : FactStatus
  /-- 电子商务经营者未在其首页显著位置持续公示上述信息或者链接标识。 -/
  violated : FactStatus

@[legal_model] def art15Publicity :
    LegalModel (FactStatus → FactStatus → Art15PublicityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_052", "2019-01-01", 15, "1"⟩,
       "电子商务经营者应当在其首页显著位置，持续公示营业执照信息、与其经营业务有关的行政许可信息、属于依照本法第十条规定的不需要办理市场主体登记情形等信息，或者上述信息的链接标识。"⟩
     methods := [.literal]
     conclusion := "电子商务经营者（`ecommerceOperator`）负有在其首页显著位置持续公示营业执照信息、与其经营业务有关的行政许可信息、属于依照本法第十条规定的不需要办理市场主体登记情形等信息或者上述信息链接标识的义务（`dutyApplies`）；义务成立而未持续公示上述信息或者链接标识（`publicDisclosureMaintained` 明确否定）时违反（`violated`）成立；义务成立而是否公示未定时未定。"
     scopeNote := "只核第15条第1款首页显著位置持续公示信息或者链接标识的义务。是否属于电子商务经营者、是否在首页显著位置持续公示相应信息或者链接标识作为外部事实提供；第15条第2款信息变更时及时更新公示信息的义务不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "主体为电子商务经营者",
       "在其首页显著位置持续公示营业执照信息、行政许可信息或者不需要办理市场主体登记情形等信息或者上述信息的链接标识"
     ] },
   fun ecommerceOperator publicDisclosureMaintained =>
     { dutyApplies := ecommerceOperator
       violated := ecommerceOperator.and publicDisclosureMaintained.not }⟩

theorem art15_duty_iff (ecommerceOperator publicDisclosureMaintained : FactStatus) :
    (art15Publicity.expected ecommerceOperator publicDisclosureMaintained).dutyApplies = .established ↔
      ecommerceOperator = .established := by
  cases ecommerceOperator <;> cases publicDisclosureMaintained <;> decide

theorem art15_duty_negated_iff (ecommerceOperator publicDisclosureMaintained : FactStatus) :
    (art15Publicity.expected ecommerceOperator publicDisclosureMaintained).dutyApplies = .negated ↔
      ecommerceOperator = .negated := by
  cases ecommerceOperator <;> cases publicDisclosureMaintained <;> decide

theorem art15_duty_undetermined_iff (ecommerceOperator publicDisclosureMaintained : FactStatus) :
    (art15Publicity.expected ecommerceOperator publicDisclosureMaintained).dutyApplies = .undetermined ↔
      ecommerceOperator = .undetermined := by
  cases ecommerceOperator <;> cases publicDisclosureMaintained <;> decide

theorem art15_violation_iff (ecommerceOperator publicDisclosureMaintained : FactStatus) :
    (art15Publicity.expected ecommerceOperator publicDisclosureMaintained).violated = .established ↔
      ecommerceOperator = .established ∧ publicDisclosureMaintained = .negated := by
  cases ecommerceOperator <;> cases publicDisclosureMaintained <;> decide

theorem art15_violation_negated_iff (ecommerceOperator publicDisclosureMaintained : FactStatus) :
    (art15Publicity.expected ecommerceOperator publicDisclosureMaintained).violated = .negated ↔
      ecommerceOperator = .negated ∨ publicDisclosureMaintained = .established := by
  cases ecommerceOperator <;> cases publicDisclosureMaintained <;> decide

theorem art15_violation_undetermined_iff (ecommerceOperator publicDisclosureMaintained : FactStatus) :
    (art15Publicity.expected ecommerceOperator publicDisclosureMaintained).violated = .undetermined ↔
      ecommerceOperator ≠ .negated ∧ publicDisclosureMaintained ≠ .established ∧
        (ecommerceOperator = .undetermined ∨ publicDisclosureMaintained = .undetermined) := by
  cases ecommerceOperator <;> cases publicDisclosureMaintained <;> decide

theorem art15_boundaries :
    (art15Publicity.expected .established .negated).violated = .established ∧
    (art15Publicity.expected .established .established).violated = .negated ∧
    (art15Publicity.expected .negated .negated).violated = .negated ∧
    (art15Publicity.expected .established .negated).dutyApplies = .established := by
  decide

theorem art15_unknown_boundaries :
    (art15Publicity.expected .established .undetermined).violated = .undetermined ∧
    (art15Publicity.expected .undetermined .negated).violated = .undetermined ∧
    (art15Publicity.expected .undetermined .established).violated = .negated ∧
    (art15Publicity.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第16条：电子商务经营者自行终止从事电子商务前三十日持续公示有关信息的义务与违反。 -/
@[legal_model] structure Art16TerminationNoticeOutcome where
  /-- 自行终止从事电子商务时提前三十日持续公示有关信息的义务成立。 -/
  dutyApplies : FactStatus
  /-- 自行终止从事电子商务而未提前三十日在首页显著位置持续公示有关信息。 -/
  violated : FactStatus

@[legal_model] def art16TerminationNotice :
    LegalModel (FactStatus → FactStatus → Art16TerminationNoticeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_052", "2019-01-01", 16, "1"⟩,
       "电子商务经营者自行终止从事电子商务的，应当提前三十日在首页显著位置持续公示有关信息。"⟩
     methods := [.literal]
     conclusion := "电子商务经营者自行终止从事电子商务（`terminatesEcommerceBusiness`）时，提前三十日在首页显著位置持续公示有关信息的义务（`dutyApplies`）成立；义务成立而未提前三十日持续公示有关信息（`noticePublishedThirtyDaysInAdvance` 明确否定）时违反（`violated`）成立；义务成立而是否公示未定时未定。"
     scopeNote := "只核第16条自行终止从事电子商务前提前三十日持续公示有关信息的义务。是否自行终止从事电子商务以及是否提前三十日在首页显著位置持续公示有关信息作为外部事实提供；三十日的数值由 `art16AdvanceNoticeDays` 固定并由 `art16_advance_notice_days_literal` 锁定；终止后的清算、售后与法律责任不在本模型展开。"
     externalFacts := [
       "电子商务经营者自行终止从事电子商务",
       "提前三十日在首页显著位置持续公示有关信息"
     ] },
   fun terminatesEcommerceBusiness noticePublishedThirtyDaysInAdvance =>
     { dutyApplies := terminatesEcommerceBusiness
       violated := terminatesEcommerceBusiness.and noticePublishedThirtyDaysInAdvance.not }⟩

theorem art16_duty_iff (terminatesEcommerceBusiness noticePublishedThirtyDaysInAdvance : FactStatus) :
    (art16TerminationNotice.expected terminatesEcommerceBusiness noticePublishedThirtyDaysInAdvance).dutyApplies = .established ↔
      terminatesEcommerceBusiness = .established := by
  cases terminatesEcommerceBusiness <;> cases noticePublishedThirtyDaysInAdvance <;> decide

theorem art16_duty_negated_iff (terminatesEcommerceBusiness noticePublishedThirtyDaysInAdvance : FactStatus) :
    (art16TerminationNotice.expected terminatesEcommerceBusiness noticePublishedThirtyDaysInAdvance).dutyApplies = .negated ↔
      terminatesEcommerceBusiness = .negated := by
  cases terminatesEcommerceBusiness <;> cases noticePublishedThirtyDaysInAdvance <;> decide

theorem art16_duty_undetermined_iff (terminatesEcommerceBusiness noticePublishedThirtyDaysInAdvance : FactStatus) :
    (art16TerminationNotice.expected terminatesEcommerceBusiness noticePublishedThirtyDaysInAdvance).dutyApplies = .undetermined ↔
      terminatesEcommerceBusiness = .undetermined := by
  cases terminatesEcommerceBusiness <;> cases noticePublishedThirtyDaysInAdvance <;> decide

theorem art16_violation_iff (terminatesEcommerceBusiness noticePublishedThirtyDaysInAdvance : FactStatus) :
    (art16TerminationNotice.expected terminatesEcommerceBusiness noticePublishedThirtyDaysInAdvance).violated = .established ↔
      terminatesEcommerceBusiness = .established ∧ noticePublishedThirtyDaysInAdvance = .negated := by
  cases terminatesEcommerceBusiness <;> cases noticePublishedThirtyDaysInAdvance <;> decide

theorem art16_violation_negated_iff (terminatesEcommerceBusiness noticePublishedThirtyDaysInAdvance : FactStatus) :
    (art16TerminationNotice.expected terminatesEcommerceBusiness noticePublishedThirtyDaysInAdvance).violated = .negated ↔
      terminatesEcommerceBusiness = .negated ∨ noticePublishedThirtyDaysInAdvance = .established := by
  cases terminatesEcommerceBusiness <;> cases noticePublishedThirtyDaysInAdvance <;> decide

theorem art16_violation_undetermined_iff (terminatesEcommerceBusiness noticePublishedThirtyDaysInAdvance : FactStatus) :
    (art16TerminationNotice.expected terminatesEcommerceBusiness noticePublishedThirtyDaysInAdvance).violated = .undetermined ↔
      terminatesEcommerceBusiness ≠ .negated ∧ noticePublishedThirtyDaysInAdvance ≠ .established ∧
        (terminatesEcommerceBusiness = .undetermined ∨ noticePublishedThirtyDaysInAdvance = .undetermined) := by
  cases terminatesEcommerceBusiness <;> cases noticePublishedThirtyDaysInAdvance <;> decide

theorem art16_boundaries :
    (art16TerminationNotice.expected .established .negated).violated = .established ∧
    (art16TerminationNotice.expected .established .established).violated = .negated ∧
    (art16TerminationNotice.expected .negated .negated).violated = .negated ∧
    (art16TerminationNotice.expected .established .negated).dutyApplies = .established := by
  decide

theorem art16_unknown_boundaries :
    (art16TerminationNotice.expected .established .undetermined).violated = .undetermined ∧
    (art16TerminationNotice.expected .undetermined .negated).violated = .undetermined ∧
    (art16TerminationNotice.expected .undetermined .established).violated = .negated ∧
    (art16TerminationNotice.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第17条第1款：电子商务经营者全面、真实、准确、及时披露商品或者服务信息的义务与违反。 -/
@[legal_model] structure Art17DisclosureOutcome where
  /-- 全面、真实、准确、及时披露商品或者服务信息的义务成立。 -/
  dutyApplies : FactStatus
  /-- 电子商务经营者未全面、真实、准确、及时披露商品或者服务信息。 -/
  violated : FactStatus

@[legal_model] def art17Disclosure :
    LegalModel (FactStatus → FactStatus → Art17DisclosureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_052", "2019-01-01", 17, "1"⟩,
       "电子商务经营者应当全面、真实、准确、及时地披露商品或者服务信息，保障消费者的知情权和选择权。"⟩
     methods := [.literal]
     conclusion := "电子商务经营者（`ecommerceOperator`）负有全面、真实、准确、及时披露商品或者服务信息的义务（`dutyApplies`）；义务成立而未全面、真实、准确、及时披露商品或者服务信息（`disclosesCompleteAccurateTimelyInformation` 明确否定）时违反（`violated`）成立；义务成立而是否披露未定时未定。"
     scopeNote := "只核第17条第1款全面、真实、准确、及时披露商品或者服务信息的义务。是否全面、真实、准确、及时披露商品或者服务信息作为外部事实提供；第17条第2款虚假或者引人误解的商业宣传见 `art17FalsePublicity`；法律责任条款不在本模型展开。"
     externalFacts := [
       "主体为电子商务经营者",
       "全面、真实、准确、及时地披露商品或者服务信息"
     ] },
   fun ecommerceOperator disclosesCompleteAccurateTimelyInformation =>
     { dutyApplies := ecommerceOperator
       violated := ecommerceOperator.and disclosesCompleteAccurateTimelyInformation.not }⟩

theorem art17_duty_iff (ecommerceOperator disclosesCompleteAccurateTimelyInformation : FactStatus) :
    (art17Disclosure.expected ecommerceOperator disclosesCompleteAccurateTimelyInformation).dutyApplies = .established ↔
      ecommerceOperator = .established := by
  cases ecommerceOperator <;> cases disclosesCompleteAccurateTimelyInformation <;> decide

theorem art17_duty_negated_iff (ecommerceOperator disclosesCompleteAccurateTimelyInformation : FactStatus) :
    (art17Disclosure.expected ecommerceOperator disclosesCompleteAccurateTimelyInformation).dutyApplies = .negated ↔
      ecommerceOperator = .negated := by
  cases ecommerceOperator <;> cases disclosesCompleteAccurateTimelyInformation <;> decide

theorem art17_duty_undetermined_iff (ecommerceOperator disclosesCompleteAccurateTimelyInformation : FactStatus) :
    (art17Disclosure.expected ecommerceOperator disclosesCompleteAccurateTimelyInformation).dutyApplies = .undetermined ↔
      ecommerceOperator = .undetermined := by
  cases ecommerceOperator <;> cases disclosesCompleteAccurateTimelyInformation <;> decide

theorem art17_violation_iff (ecommerceOperator disclosesCompleteAccurateTimelyInformation : FactStatus) :
    (art17Disclosure.expected ecommerceOperator disclosesCompleteAccurateTimelyInformation).violated = .established ↔
      ecommerceOperator = .established ∧ disclosesCompleteAccurateTimelyInformation = .negated := by
  cases ecommerceOperator <;> cases disclosesCompleteAccurateTimelyInformation <;> decide

theorem art17_violation_negated_iff (ecommerceOperator disclosesCompleteAccurateTimelyInformation : FactStatus) :
    (art17Disclosure.expected ecommerceOperator disclosesCompleteAccurateTimelyInformation).violated = .negated ↔
      ecommerceOperator = .negated ∨ disclosesCompleteAccurateTimelyInformation = .established := by
  cases ecommerceOperator <;> cases disclosesCompleteAccurateTimelyInformation <;> decide

theorem art17_violation_undetermined_iff (ecommerceOperator disclosesCompleteAccurateTimelyInformation : FactStatus) :
    (art17Disclosure.expected ecommerceOperator disclosesCompleteAccurateTimelyInformation).violated = .undetermined ↔
      ecommerceOperator ≠ .negated ∧ disclosesCompleteAccurateTimelyInformation ≠ .established ∧
        (ecommerceOperator = .undetermined ∨ disclosesCompleteAccurateTimelyInformation = .undetermined) := by
  cases ecommerceOperator <;> cases disclosesCompleteAccurateTimelyInformation <;> decide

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

/-- 第17条第2款：禁止以虚构交易、编造用户评价等方式进行虚假或者引人误解的商业宣传，欺骗、误导消费者。 -/
@[legal_model] def art17FalsePublicity :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_052", "2019-01-01", 17, "2"⟩,
       "电子商务经营者不得以虚构交易、编造用户评价等方式进行虚假或者引人误解的商业宣传，欺骗、误导消费者。"⟩
     methods := [.literal]
     conclusion := "电子商务经营者（`ecommerceOperator`）、以虚构交易、编造用户评价等方式进行虚假或者引人误解的商业宣传（`conductsFalseOrMisleadingPublicity`）且欺骗、误导消费者（`deceivesOrMisleadsConsumers`）均确认时，违反第17条第2款禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第17条第2款禁止虚假或者引人误解的商业宣传并欺骗、误导消费者。宣传是否以虚构交易、编造用户评价等方式进行、是否属于虚假或者引人误解的商业宣传以及是否欺骗、误导消费者作为外部事实提供；广告法上的责任与其他条款不在本模型展开。"
     externalFacts := [
       "电子商务经营者以虚构交易、编造用户评价等方式进行虚假或者引人误解的商业宣传",
       "该宣传欺骗、误导消费者"
     ] },
   fun ecommerceOperator conductsFalseOrMisleadingPublicity deceivesOrMisleadsConsumers =>
     ecommerceOperator.and (conductsFalseOrMisleadingPublicity.and deceivesOrMisleadsConsumers)⟩

theorem art17_false_publicity_iff (ecommerceOperator conductsFalseOrMisleadingPublicity deceivesOrMisleadsConsumers : FactStatus) :
    art17FalsePublicity.expected ecommerceOperator conductsFalseOrMisleadingPublicity deceivesOrMisleadsConsumers = .established ↔
      ecommerceOperator = .established ∧ conductsFalseOrMisleadingPublicity = .established ∧ deceivesOrMisleadsConsumers = .established := by
  cases ecommerceOperator <;> cases conductsFalseOrMisleadingPublicity <;> cases deceivesOrMisleadsConsumers <;> decide

theorem art17_false_publicity_negated_iff (ecommerceOperator conductsFalseOrMisleadingPublicity deceivesOrMisleadsConsumers : FactStatus) :
    art17FalsePublicity.expected ecommerceOperator conductsFalseOrMisleadingPublicity deceivesOrMisleadsConsumers = .negated ↔
      ecommerceOperator = .negated ∨ conductsFalseOrMisleadingPublicity = .negated ∨ deceivesOrMisleadsConsumers = .negated := by
  cases ecommerceOperator <;> cases conductsFalseOrMisleadingPublicity <;> cases deceivesOrMisleadsConsumers <;> decide

theorem art17_false_publicity_undetermined_iff (ecommerceOperator conductsFalseOrMisleadingPublicity deceivesOrMisleadsConsumers : FactStatus) :
    art17FalsePublicity.expected ecommerceOperator conductsFalseOrMisleadingPublicity deceivesOrMisleadsConsumers = .undetermined ↔
      ecommerceOperator ≠ .negated ∧ conductsFalseOrMisleadingPublicity ≠ .negated ∧ deceivesOrMisleadsConsumers ≠ .negated ∧
        (ecommerceOperator = .undetermined ∨ conductsFalseOrMisleadingPublicity = .undetermined ∨ deceivesOrMisleadsConsumers = .undetermined) := by
  cases ecommerceOperator <;> cases conductsFalseOrMisleadingPublicity <;> cases deceivesOrMisleadsConsumers <;> decide

theorem art17_false_publicity_boundaries :
    art17FalsePublicity.expected .established .established .established = .established ∧
    art17FalsePublicity.expected .established .negated .established = .negated ∧
    art17FalsePublicity.expected .negated .established .established = .negated ∧
    art17FalsePublicity.expected .established .established .negated = .negated := by
  decide

theorem art17_false_publicity_unknown_boundaries :
    art17FalsePublicity.expected .established .undetermined .established = .undetermined ∧
    art17FalsePublicity.expected .undetermined .established .established = .undetermined ∧
    art17FalsePublicity.expected .negated .undetermined .undetermined = .negated ∧
    art17FalsePublicity.expected .undetermined .undetermined .undetermined = .undetermined := by
  decide

/-- 第24条第2款：收到用户信息查询、更正、删除或者注销申请后核实身份并及时处理的义务与违反。 -/
@[legal_model] structure Art24UserInfoOutcome where
  /-- 收到用户信息查询、更正、删除或者注销申请后核实身份并及时处理的义务成立。 -/
  dutyApplies : FactStatus
  /-- 收到申请而未在核实身份后及时提供查询、更正、删除服务或者在用户注销时未立即删除用户信息。 -/
  violated : FactStatus

@[legal_model] def art24UserInfo :
    LegalModel (FactStatus → FactStatus → Art24UserInfoOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_052", "2019-01-01", 24, "2"⟩,
       "电子商务经营者收到用户信息查询或者更正、删除的申请的，应当在核实身份后及时提供查询或者更正、删除用户信息。用户注销的，电子商务经营者应当立即删除该用户的信息；依照法律、行政法规的规定或者双方约定保存的，依照其规定。"⟩
     methods := [.literal]
     conclusion := "电子商务经营者收到用户信息查询、更正、删除或者注销的申请（`userRequestReceived`）时，在核实身份后及时提供查询、更正、删除用户信息或者在注销时立即删除该用户信息的义务（`dutyApplies`）成立；义务成立而未核实身份后及时处理（`requestHandledAfterIdentityVerification` 明确否定）时违反（`violated`）成立；义务成立而是否处理未定时未定。"
     scopeNote := "只核第24条第2款收到申请后的身份核实与及时处理义务。是否收到申请、是否核实身份并及时处理以及法律、行政法规规定或者双方约定保存的例外，均作为外部事实提供；第24条第1款明示查询、更正、删除、注销的方式程序且不得设置不合理条件的义务不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "电子商务经营者收到用户信息查询、更正、删除或者注销的申请",
       "核实身份后及时提供查询、更正、删除用户信息，或者在用户注销时立即删除该用户的信息（法律、行政法规规定或者双方约定保存的除外）"
     ] },
   fun userRequestReceived requestHandledAfterIdentityVerification =>
     { dutyApplies := userRequestReceived
       violated := userRequestReceived.and requestHandledAfterIdentityVerification.not }⟩

theorem art24_duty_iff (userRequestReceived requestHandledAfterIdentityVerification : FactStatus) :
    (art24UserInfo.expected userRequestReceived requestHandledAfterIdentityVerification).dutyApplies = .established ↔
      userRequestReceived = .established := by
  cases userRequestReceived <;> cases requestHandledAfterIdentityVerification <;> decide

theorem art24_duty_negated_iff (userRequestReceived requestHandledAfterIdentityVerification : FactStatus) :
    (art24UserInfo.expected userRequestReceived requestHandledAfterIdentityVerification).dutyApplies = .negated ↔
      userRequestReceived = .negated := by
  cases userRequestReceived <;> cases requestHandledAfterIdentityVerification <;> decide

theorem art24_duty_undetermined_iff (userRequestReceived requestHandledAfterIdentityVerification : FactStatus) :
    (art24UserInfo.expected userRequestReceived requestHandledAfterIdentityVerification).dutyApplies = .undetermined ↔
      userRequestReceived = .undetermined := by
  cases userRequestReceived <;> cases requestHandledAfterIdentityVerification <;> decide

theorem art24_violation_iff (userRequestReceived requestHandledAfterIdentityVerification : FactStatus) :
    (art24UserInfo.expected userRequestReceived requestHandledAfterIdentityVerification).violated = .established ↔
      userRequestReceived = .established ∧ requestHandledAfterIdentityVerification = .negated := by
  cases userRequestReceived <;> cases requestHandledAfterIdentityVerification <;> decide

theorem art24_violation_negated_iff (userRequestReceived requestHandledAfterIdentityVerification : FactStatus) :
    (art24UserInfo.expected userRequestReceived requestHandledAfterIdentityVerification).violated = .negated ↔
      userRequestReceived = .negated ∨ requestHandledAfterIdentityVerification = .established := by
  cases userRequestReceived <;> cases requestHandledAfterIdentityVerification <;> decide

theorem art24_violation_undetermined_iff (userRequestReceived requestHandledAfterIdentityVerification : FactStatus) :
    (art24UserInfo.expected userRequestReceived requestHandledAfterIdentityVerification).violated = .undetermined ↔
      userRequestReceived ≠ .negated ∧ requestHandledAfterIdentityVerification ≠ .established ∧
        (userRequestReceived = .undetermined ∨ requestHandledAfterIdentityVerification = .undetermined) := by
  cases userRequestReceived <;> cases requestHandledAfterIdentityVerification <;> decide

theorem art24_boundaries :
    (art24UserInfo.expected .established .negated).violated = .established ∧
    (art24UserInfo.expected .established .established).violated = .negated ∧
    (art24UserInfo.expected .negated .negated).violated = .negated ∧
    (art24UserInfo.expected .established .negated).dutyApplies = .established := by
  decide

theorem art24_unknown_boundaries :
    (art24UserInfo.expected .established .undetermined).violated = .undetermined ∧
    (art24UserInfo.expected .undetermined .negated).violated = .undetermined ∧
    (art24UserInfo.expected .undetermined .established).violated = .negated ∧
    (art24UserInfo.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第27条第1款：电子商务平台经营者对申请进入平台的经营者身份信息进行核验、登记、建立档案并定期更新的义务与违反。 -/
@[legal_model] structure Art27VerificationOutcome where
  /-- 要求进入平台的经营者提交真实信息并核验、登记、建档、定期更新的义务成立。 -/
  dutyApplies : FactStatus
  /-- 电子商务平台经营者未履行对进入平台经营者的核验、登记、建档与定期更新义务。 -/
  violated : FactStatus

@[legal_model] def art27PlatformVerification :
    LegalModel (FactStatus → FactStatus → Art27VerificationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_052", "2019-01-01", 27, "1"⟩,
       "电子商务平台经营者应当要求申请进入平台销售商品或者提供服务的经营者提交其身份、地址、联系方式、行政许可等真实信息，进行核验、登记，建立登记档案，并定期核验更新。"⟩
     methods := [.literal]
     conclusion := "电子商务平台经营者（`platformOperator`）负有要求申请进入平台销售商品或者提供服务的经营者提交身份、地址、联系方式、行政许可等真实信息，进行核验、登记，建立登记档案并定期核验更新的义务（`dutyApplies`）；义务成立而未履行上述核验、登记、建档与更新义务（`verificationRegistrationMaintained` 明确否定）时违反（`violated`）成立；义务成立而是否履行未定时未定。"
     scopeNote := "只核第27条第1款对申请进入平台经营者身份信息的核验、登记、建档与定期更新义务。主体是否为电子商务平台经营者、是否履行上述义务以及所提交信息是否真实、完整作为外部事实提供；第27条第2款为非经营用户提供服务的有关规定不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "主体为电子商务平台经营者",
       "要求进入平台的经营者提交身份、地址、联系方式、行政许可等真实信息，并完成核验、登记、建立登记档案和定期核验更新"
     ] },
   fun platformOperator verificationRegistrationMaintained =>
     { dutyApplies := platformOperator
       violated := platformOperator.and verificationRegistrationMaintained.not }⟩

theorem art27_duty_iff (platformOperator verificationRegistrationMaintained : FactStatus) :
    (art27PlatformVerification.expected platformOperator verificationRegistrationMaintained).dutyApplies = .established ↔
      platformOperator = .established := by
  cases platformOperator <;> cases verificationRegistrationMaintained <;> decide

theorem art27_duty_negated_iff (platformOperator verificationRegistrationMaintained : FactStatus) :
    (art27PlatformVerification.expected platformOperator verificationRegistrationMaintained).dutyApplies = .negated ↔
      platformOperator = .negated := by
  cases platformOperator <;> cases verificationRegistrationMaintained <;> decide

theorem art27_duty_undetermined_iff (platformOperator verificationRegistrationMaintained : FactStatus) :
    (art27PlatformVerification.expected platformOperator verificationRegistrationMaintained).dutyApplies = .undetermined ↔
      platformOperator = .undetermined := by
  cases platformOperator <;> cases verificationRegistrationMaintained <;> decide

theorem art27_violation_iff (platformOperator verificationRegistrationMaintained : FactStatus) :
    (art27PlatformVerification.expected platformOperator verificationRegistrationMaintained).violated = .established ↔
      platformOperator = .established ∧ verificationRegistrationMaintained = .negated := by
  cases platformOperator <;> cases verificationRegistrationMaintained <;> decide

theorem art27_violation_negated_iff (platformOperator verificationRegistrationMaintained : FactStatus) :
    (art27PlatformVerification.expected platformOperator verificationRegistrationMaintained).violated = .negated ↔
      platformOperator = .negated ∨ verificationRegistrationMaintained = .established := by
  cases platformOperator <;> cases verificationRegistrationMaintained <;> decide

theorem art27_violation_undetermined_iff (platformOperator verificationRegistrationMaintained : FactStatus) :
    (art27PlatformVerification.expected platformOperator verificationRegistrationMaintained).violated = .undetermined ↔
      platformOperator ≠ .negated ∧ verificationRegistrationMaintained ≠ .established ∧
        (platformOperator = .undetermined ∨ verificationRegistrationMaintained = .undetermined) := by
  cases platformOperator <;> cases verificationRegistrationMaintained <;> decide

theorem art27_boundaries :
    (art27PlatformVerification.expected .established .negated).violated = .established ∧
    (art27PlatformVerification.expected .established .established).violated = .negated ∧
    (art27PlatformVerification.expected .negated .negated).violated = .negated ∧
    (art27PlatformVerification.expected .established .negated).dutyApplies = .established := by
  decide

theorem art27_unknown_boundaries :
    (art27PlatformVerification.expected .established .undetermined).violated = .undetermined ∧
    (art27PlatformVerification.expected .undetermined .negated).violated = .undetermined ∧
    (art27PlatformVerification.expected .undetermined .established).violated = .negated ∧
    (art27PlatformVerification.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第28条第1款：电子商务平台经营者向市场监督管理部门报送平台内经营者身份信息、提示办理登记并配合提供便利的义务与违反。 -/
@[legal_model] structure Art28MarketReportingOutcome where
  /-- 向市场监督管理部门报送身份信息、提示办理登记并配合提供便利的义务成立。 -/
  dutyApplies : FactStatus
  /-- 电子商务平台经营者未履行向市场监督管理部门报送、提示与配合义务。 -/
  violated : FactStatus

@[legal_model] def art28MarketReporting :
    LegalModel (FactStatus → FactStatus → Art28MarketReportingOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_052", "2019-01-01", 28, "1"⟩,
       "电子商务平台经营者应当按照规定向市场监督管理部门报送平台内经营者的身份信息，提示未办理市场主体登记的经营者依法办理登记，并配合市场监督管理部门，针对电子商务的特点，为应当办理市场主体登记的经营者办理登记提供便利。"⟩
     methods := [.literal]
     conclusion := "电子商务平台经营者（`platformOperator`）负有按规定向市场监督管理部门报送平台内经营者身份信息、提示未办理市场主体登记的经营者依法办理登记，并配合市场监督管理部门为应当办理登记的经营者办理登记提供便利的义务（`dutyApplies`）；义务成立而未履行上述报送、提示与配合义务（`marketRegulatorReportingCompleted` 明确否定）时违反（`violated`）成立；义务成立而是否履行未定时未定。"
     scopeNote := "只核第28条第1款向市场监督管理部门报送身份信息、提示办理登记并配合提供便利的义务。报送是否符合规定、是否提示以及是否配合提供便利作为外部事实提供；第28条第2款向税务部门报送信息并提示办理税务登记的义务见 `art28TaxReporting`；法律责任条款不在本模型展开。"
     externalFacts := [
       "主体为电子商务平台经营者",
       "按规定向市场监督管理部门报送平台内经营者身份信息、提示办理市场主体登记并为办理登记提供便利"
     ] },
   fun platformOperator marketRegulatorReportingCompleted =>
     { dutyApplies := platformOperator
       violated := platformOperator.and marketRegulatorReportingCompleted.not }⟩

theorem art28_duty_iff (platformOperator marketRegulatorReportingCompleted : FactStatus) :
    (art28MarketReporting.expected platformOperator marketRegulatorReportingCompleted).dutyApplies = .established ↔
      platformOperator = .established := by
  cases platformOperator <;> cases marketRegulatorReportingCompleted <;> decide

theorem art28_duty_negated_iff (platformOperator marketRegulatorReportingCompleted : FactStatus) :
    (art28MarketReporting.expected platformOperator marketRegulatorReportingCompleted).dutyApplies = .negated ↔
      platformOperator = .negated := by
  cases platformOperator <;> cases marketRegulatorReportingCompleted <;> decide

theorem art28_duty_undetermined_iff (platformOperator marketRegulatorReportingCompleted : FactStatus) :
    (art28MarketReporting.expected platformOperator marketRegulatorReportingCompleted).dutyApplies = .undetermined ↔
      platformOperator = .undetermined := by
  cases platformOperator <;> cases marketRegulatorReportingCompleted <;> decide

theorem art28_violation_iff (platformOperator marketRegulatorReportingCompleted : FactStatus) :
    (art28MarketReporting.expected platformOperator marketRegulatorReportingCompleted).violated = .established ↔
      platformOperator = .established ∧ marketRegulatorReportingCompleted = .negated := by
  cases platformOperator <;> cases marketRegulatorReportingCompleted <;> decide

theorem art28_violation_negated_iff (platformOperator marketRegulatorReportingCompleted : FactStatus) :
    (art28MarketReporting.expected platformOperator marketRegulatorReportingCompleted).violated = .negated ↔
      platformOperator = .negated ∨ marketRegulatorReportingCompleted = .established := by
  cases platformOperator <;> cases marketRegulatorReportingCompleted <;> decide

theorem art28_violation_undetermined_iff (platformOperator marketRegulatorReportingCompleted : FactStatus) :
    (art28MarketReporting.expected platformOperator marketRegulatorReportingCompleted).violated = .undetermined ↔
      platformOperator ≠ .negated ∧ marketRegulatorReportingCompleted ≠ .established ∧
        (platformOperator = .undetermined ∨ marketRegulatorReportingCompleted = .undetermined) := by
  cases platformOperator <;> cases marketRegulatorReportingCompleted <;> decide

theorem art28_boundaries :
    (art28MarketReporting.expected .established .negated).violated = .established ∧
    (art28MarketReporting.expected .established .established).violated = .negated ∧
    (art28MarketReporting.expected .negated .negated).violated = .negated ∧
    (art28MarketReporting.expected .established .negated).dutyApplies = .established := by
  decide

theorem art28_unknown_boundaries :
    (art28MarketReporting.expected .established .undetermined).violated = .undetermined ∧
    (art28MarketReporting.expected .undetermined .negated).violated = .undetermined ∧
    (art28MarketReporting.expected .undetermined .established).violated = .negated ∧
    (art28MarketReporting.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第28条第2款：电子商务平台经营者向税务部门报送平台内经营者身份信息和纳税有关信息、提示办理税务登记的义务与违反。 -/
@[legal_model] structure Art28TaxReportingOutcome where
  /-- 向税务部门报送身份信息和纳税有关信息并提示办理税务登记的义务成立。 -/
  dutyApplies : FactStatus
  /-- 电子商务平台经营者未履行向税务部门报送信息与提示办理税务登记的义务。 -/
  violated : FactStatus

@[legal_model] def art28TaxReporting :
    LegalModel (FactStatus → FactStatus → Art28TaxReportingOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_052", "2019-01-01", 28, "2"⟩,
       "电子商务平台经营者应当依照税收征收管理法律、行政法规的规定，向税务部门报送平台内经营者的身份信息和与纳税有关的信息，并应当提示依照本法第十条规定不需要办理市场主体登记的电子商务经营者依照本法第十一条第二款的规定办理税务登记。"⟩
     methods := [.literal]
     conclusion := "电子商务平台经营者（`platformOperator`）负有依照税收征收管理法律、行政法规规定向税务部门报送平台内经营者身份信息和与纳税有关的信息，并提示依照本法第十条规定不需要办理市场主体登记的电子商务经营者办理税务登记的义务（`dutyApplies`）；义务成立而未履行上述报送与提示义务（`taxReportingCompleted` 明确否定）时违反（`violated`）成立；义务成立而是否履行未定时未定。"
     scopeNote := "只核第28条第2款向税务部门报送身份信息和纳税有关信息并提示办理税务登记的义务。报送是否符合规定、是否提示办理税务登记作为外部事实提供；第28条第1款市场监管部门报送义务见 `art28MarketReporting`；税收征收管理的其他义务与法律责任不在本模型展开。"
     externalFacts := [
       "主体为电子商务平台经营者",
       "依照税收征收管理法律、行政法规规定向税务部门报送平台内经营者身份信息和纳税有关信息，并提示依法办理税务登记"
     ] },
   fun platformOperator taxReportingCompleted =>
     { dutyApplies := platformOperator
       violated := platformOperator.and taxReportingCompleted.not }⟩

theorem art28_tax_duty_iff (platformOperator taxReportingCompleted : FactStatus) :
    (art28TaxReporting.expected platformOperator taxReportingCompleted).dutyApplies = .established ↔
      platformOperator = .established := by
  cases platformOperator <;> cases taxReportingCompleted <;> decide

theorem art28_tax_duty_negated_iff (platformOperator taxReportingCompleted : FactStatus) :
    (art28TaxReporting.expected platformOperator taxReportingCompleted).dutyApplies = .negated ↔
      platformOperator = .negated := by
  cases platformOperator <;> cases taxReportingCompleted <;> decide

theorem art28_tax_duty_undetermined_iff (platformOperator taxReportingCompleted : FactStatus) :
    (art28TaxReporting.expected platformOperator taxReportingCompleted).dutyApplies = .undetermined ↔
      platformOperator = .undetermined := by
  cases platformOperator <;> cases taxReportingCompleted <;> decide

theorem art28_tax_violation_iff (platformOperator taxReportingCompleted : FactStatus) :
    (art28TaxReporting.expected platformOperator taxReportingCompleted).violated = .established ↔
      platformOperator = .established ∧ taxReportingCompleted = .negated := by
  cases platformOperator <;> cases taxReportingCompleted <;> decide

theorem art28_tax_violation_negated_iff (platformOperator taxReportingCompleted : FactStatus) :
    (art28TaxReporting.expected platformOperator taxReportingCompleted).violated = .negated ↔
      platformOperator = .negated ∨ taxReportingCompleted = .established := by
  cases platformOperator <;> cases taxReportingCompleted <;> decide

theorem art28_tax_violation_undetermined_iff (platformOperator taxReportingCompleted : FactStatus) :
    (art28TaxReporting.expected platformOperator taxReportingCompleted).violated = .undetermined ↔
      platformOperator ≠ .negated ∧ taxReportingCompleted ≠ .established ∧
        (platformOperator = .undetermined ∨ taxReportingCompleted = .undetermined) := by
  cases platformOperator <;> cases taxReportingCompleted <;> decide

theorem art28_tax_boundaries :
    (art28TaxReporting.expected .established .negated).violated = .established ∧
    (art28TaxReporting.expected .established .established).violated = .negated ∧
    (art28TaxReporting.expected .negated .negated).violated = .negated ∧
    (art28TaxReporting.expected .established .negated).dutyApplies = .established := by
  decide

theorem art28_tax_unknown_boundaries :
    (art28TaxReporting.expected .established .undetermined).violated = .undetermined ∧
    (art28TaxReporting.expected .undetermined .negated).violated = .undetermined ∧
    (art28TaxReporting.expected .undetermined .established).violated = .negated ∧
    (art28TaxReporting.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第29条：电子商务平台经营者发现平台内商品或者服务信息违反本法第十二条、第十三条规定情形时采取必要处置措施并报告的义务与违反。 -/
@[legal_model] structure Art29DisposalOutcome where
  /-- 发现违法商品或者服务信息时采取必要处置措施并报告的义务成立。 -/
  dutyApplies : FactStatus
  /-- 发现违法商品或者服务信息而未采取必要处置措施或者未向有关主管部门报告。 -/
  violated : FactStatus

@[legal_model] def art29PlatformDisposal :
    LegalModel (FactStatus → FactStatus → Art29DisposalOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_052", "2019-01-01", 29, "1"⟩,
       "电子商务平台经营者发现平台内的商品或者服务信息存在违反本法第十二条、第十三条规定情形的，应当依法采取必要的处置措施，并向有关主管部门报告。"⟩
     methods := [.literal]
     conclusion := "电子商务平台经营者发现平台内的商品或者服务信息存在违反本法第十二条、第十三条规定情形（`discoversViolatingInformation`）时，依法采取必要的处置措施并向有关主管部门报告的义务（`dutyApplies`）成立；义务成立而未采取必要处置措施或者未向有关主管部门报告（`disposalMeasuresAndReportCompleted` 明确否定）时违反（`violated`）成立；义务成立而是否处置、报告未定时未定。"
     scopeNote := "只核第29条发现违反第十二条、第十三条情形时的必要处置措施与报告义务。平台内商品或者服务信息是否存在违法情形、是否采取必要处置措施以及是否向有关主管部门报告作为外部事实提供；第十二条、第十三条的实体要求以及第38条第2款、第83条等相应责任不在本模型展开。"
     externalFacts := [
       "电子商务平台经营者发现平台内商品或者服务信息存在违反本法第十二条、第十三条规定情形",
       "依法采取必要的处置措施并向有关主管部门报告"
     ] },
   fun discoversViolatingInformation disposalMeasuresAndReportCompleted =>
     { dutyApplies := discoversViolatingInformation
       violated := discoversViolatingInformation.and disposalMeasuresAndReportCompleted.not }⟩

theorem art29_duty_iff (discoversViolatingInformation disposalMeasuresAndReportCompleted : FactStatus) :
    (art29PlatformDisposal.expected discoversViolatingInformation disposalMeasuresAndReportCompleted).dutyApplies = .established ↔
      discoversViolatingInformation = .established := by
  cases discoversViolatingInformation <;> cases disposalMeasuresAndReportCompleted <;> decide

theorem art29_duty_negated_iff (discoversViolatingInformation disposalMeasuresAndReportCompleted : FactStatus) :
    (art29PlatformDisposal.expected discoversViolatingInformation disposalMeasuresAndReportCompleted).dutyApplies = .negated ↔
      discoversViolatingInformation = .negated := by
  cases discoversViolatingInformation <;> cases disposalMeasuresAndReportCompleted <;> decide

theorem art29_duty_undetermined_iff (discoversViolatingInformation disposalMeasuresAndReportCompleted : FactStatus) :
    (art29PlatformDisposal.expected discoversViolatingInformation disposalMeasuresAndReportCompleted).dutyApplies = .undetermined ↔
      discoversViolatingInformation = .undetermined := by
  cases discoversViolatingInformation <;> cases disposalMeasuresAndReportCompleted <;> decide

theorem art29_violation_iff (discoversViolatingInformation disposalMeasuresAndReportCompleted : FactStatus) :
    (art29PlatformDisposal.expected discoversViolatingInformation disposalMeasuresAndReportCompleted).violated = .established ↔
      discoversViolatingInformation = .established ∧ disposalMeasuresAndReportCompleted = .negated := by
  cases discoversViolatingInformation <;> cases disposalMeasuresAndReportCompleted <;> decide

theorem art29_violation_negated_iff (discoversViolatingInformation disposalMeasuresAndReportCompleted : FactStatus) :
    (art29PlatformDisposal.expected discoversViolatingInformation disposalMeasuresAndReportCompleted).violated = .negated ↔
      discoversViolatingInformation = .negated ∨ disposalMeasuresAndReportCompleted = .established := by
  cases discoversViolatingInformation <;> cases disposalMeasuresAndReportCompleted <;> decide

theorem art29_violation_undetermined_iff (discoversViolatingInformation disposalMeasuresAndReportCompleted : FactStatus) :
    (art29PlatformDisposal.expected discoversViolatingInformation disposalMeasuresAndReportCompleted).violated = .undetermined ↔
      discoversViolatingInformation ≠ .negated ∧ disposalMeasuresAndReportCompleted ≠ .established ∧
        (discoversViolatingInformation = .undetermined ∨ disposalMeasuresAndReportCompleted = .undetermined) := by
  cases discoversViolatingInformation <;> cases disposalMeasuresAndReportCompleted <;> decide

theorem art29_boundaries :
    (art29PlatformDisposal.expected .established .negated).violated = .established ∧
    (art29PlatformDisposal.expected .established .established).violated = .negated ∧
    (art29PlatformDisposal.expected .negated .negated).violated = .negated ∧
    (art29PlatformDisposal.expected .established .negated).dutyApplies = .established := by
  decide

theorem art29_unknown_boundaries :
    (art29PlatformDisposal.expected .established .undetermined).violated = .undetermined ∧
    (art29PlatformDisposal.expected .undetermined .negated).violated = .undetermined ∧
    (art29PlatformDisposal.expected .undetermined .established).violated = .negated ∧
    (art29PlatformDisposal.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第30条第1款：电子商务平台经营者采取技术措施和其他必要措施保障网络安全、稳定运行的义务与违反。 -/
@[legal_model] structure Art30NetworkSecurityOutcome where
  /-- 采取技术措施和其他必要措施保障网络安全、稳定运行等的义务成立。 -/
  dutyApplies : FactStatus
  /-- 电子商务平台经营者未履行网络安全、稳定运行保障义务。 -/
  violated : FactStatus

@[legal_model] def art30NetworkSecurity :
    LegalModel (FactStatus → FactStatus → Art30NetworkSecurityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_052", "2019-01-01", 30, "1"⟩,
       "电子商务平台经营者应当采取技术措施和其他必要措施保证其网络安全、稳定运行，防范网络违法犯罪活动，有效应对网络安全事件，保障电子商务交易安全。"⟩
     methods := [.literal]
     conclusion := "电子商务平台经营者（`platformOperator`）负有采取技术措施和其他必要措施保证其网络安全、稳定运行，防范网络违法犯罪活动，有效应对网络安全事件，保障电子商务交易安全的义务（`dutyApplies`）；义务成立而未履行上述网络安全保障义务（`networkSecurityMaintained` 明确否定）时违反（`violated`）成立；义务成立而是否履行未定时未定。"
     scopeNote := "只核第30条第1款采取技术措施和其他必要措施保证网络安全、稳定运行等义务。是否采取技术措施和其他必要措施、是否防范网络违法犯罪、应对网络安全事件和保障交易安全作为外部事实提供；第30条第2款应急预案与事件报告义务见 `art30EmergencyResponse`；网络安全法上的其他义务与法律责任不在本模型展开。"
     externalFacts := [
       "主体为电子商务平台经营者",
       "采取技术措施和其他必要措施保证网络安全稳定运行、防范网络违法犯罪活动、有效应对网络安全事件并保障电子商务交易安全"
     ] },
   fun platformOperator networkSecurityMaintained =>
     { dutyApplies := platformOperator
       violated := platformOperator.and networkSecurityMaintained.not }⟩

theorem art30_duty_iff (platformOperator networkSecurityMaintained : FactStatus) :
    (art30NetworkSecurity.expected platformOperator networkSecurityMaintained).dutyApplies = .established ↔
      platformOperator = .established := by
  cases platformOperator <;> cases networkSecurityMaintained <;> decide

theorem art30_duty_negated_iff (platformOperator networkSecurityMaintained : FactStatus) :
    (art30NetworkSecurity.expected platformOperator networkSecurityMaintained).dutyApplies = .negated ↔
      platformOperator = .negated := by
  cases platformOperator <;> cases networkSecurityMaintained <;> decide

theorem art30_duty_undetermined_iff (platformOperator networkSecurityMaintained : FactStatus) :
    (art30NetworkSecurity.expected platformOperator networkSecurityMaintained).dutyApplies = .undetermined ↔
      platformOperator = .undetermined := by
  cases platformOperator <;> cases networkSecurityMaintained <;> decide

theorem art30_violation_iff (platformOperator networkSecurityMaintained : FactStatus) :
    (art30NetworkSecurity.expected platformOperator networkSecurityMaintained).violated = .established ↔
      platformOperator = .established ∧ networkSecurityMaintained = .negated := by
  cases platformOperator <;> cases networkSecurityMaintained <;> decide

theorem art30_violation_negated_iff (platformOperator networkSecurityMaintained : FactStatus) :
    (art30NetworkSecurity.expected platformOperator networkSecurityMaintained).violated = .negated ↔
      platformOperator = .negated ∨ networkSecurityMaintained = .established := by
  cases platformOperator <;> cases networkSecurityMaintained <;> decide

theorem art30_violation_undetermined_iff (platformOperator networkSecurityMaintained : FactStatus) :
    (art30NetworkSecurity.expected platformOperator networkSecurityMaintained).violated = .undetermined ↔
      platformOperator ≠ .negated ∧ networkSecurityMaintained ≠ .established ∧
        (platformOperator = .undetermined ∨ networkSecurityMaintained = .undetermined) := by
  cases platformOperator <;> cases networkSecurityMaintained <;> decide

theorem art30_boundaries :
    (art30NetworkSecurity.expected .established .negated).violated = .established ∧
    (art30NetworkSecurity.expected .established .established).violated = .negated ∧
    (art30NetworkSecurity.expected .negated .negated).violated = .negated ∧
    (art30NetworkSecurity.expected .established .negated).dutyApplies = .established := by
  decide

theorem art30_unknown_boundaries :
    (art30NetworkSecurity.expected .established .undetermined).violated = .undetermined ∧
    (art30NetworkSecurity.expected .undetermined .negated).violated = .undetermined ∧
    (art30NetworkSecurity.expected .undetermined .established).violated = .negated ∧
    (art30NetworkSecurity.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第30条第2款：电子商务平台经营者制定网络安全事件应急预案并在事件发生时启动预案、采取补救措施并报告的义务与违反。 -/
@[legal_model] structure Art30EmergencyResponseOutcome where
  /-- 制定网络安全事件应急预案并在事件发生时启动预案、采取补救措施并报告的义务成立。 -/
  dutyApplies : FactStatus
  /-- 电子商务平台经营者未制定应急预案或者发生网络安全事件时未立即启动、采取补救措施并报告。 -/
  violated : FactStatus

@[legal_model] def art30EmergencyResponse :
    LegalModel (FactStatus → FactStatus → Art30EmergencyResponseOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_052", "2019-01-01", 30, "2"⟩,
       "电子商务平台经营者应当制定网络安全事件应急预案，发生网络安全事件时，应当立即启动应急预案，采取相应的补救措施，并向有关主管部门报告。"⟩
     methods := [.literal]
     conclusion := "电子商务平台经营者（`platformOperator`）负有制定网络安全事件应急预案，并在发生网络安全事件时立即启动应急预案、采取相应补救措施并向有关主管部门报告的义务（`dutyApplies`）；义务成立而未制定应急预案或者发生事件时未立即启动、采取补救措施并报告（`emergencyPlanAndResponseCompleted` 明确否定）时违反（`violated`）成立；义务成立而是否履行未定时未定。"
     scopeNote := "只核第30条第2款网络安全事件应急预案的制定与事件发生时的启动、补救、报告义务。是否制定应急预案、是否发生网络安全事件以及是否立即启动并采取补救措施、报告作为外部事实提供；第30条第1款网络安全保障义务见 `art30NetworkSecurity`；法律责任条款不在本模型展开。"
     externalFacts := [
       "主体为电子商务平台经营者",
       "制定网络安全事件应急预案，发生网络安全事件时立即启动应急预案、采取相应的补救措施并向有关主管部门报告"
     ] },
   fun platformOperator emergencyPlanAndResponseCompleted =>
     { dutyApplies := platformOperator
       violated := platformOperator.and emergencyPlanAndResponseCompleted.not }⟩

theorem art30_emergency_duty_iff (platformOperator emergencyPlanAndResponseCompleted : FactStatus) :
    (art30EmergencyResponse.expected platformOperator emergencyPlanAndResponseCompleted).dutyApplies = .established ↔
      platformOperator = .established := by
  cases platformOperator <;> cases emergencyPlanAndResponseCompleted <;> decide

theorem art30_emergency_duty_negated_iff (platformOperator emergencyPlanAndResponseCompleted : FactStatus) :
    (art30EmergencyResponse.expected platformOperator emergencyPlanAndResponseCompleted).dutyApplies = .negated ↔
      platformOperator = .negated := by
  cases platformOperator <;> cases emergencyPlanAndResponseCompleted <;> decide

theorem art30_emergency_duty_undetermined_iff (platformOperator emergencyPlanAndResponseCompleted : FactStatus) :
    (art30EmergencyResponse.expected platformOperator emergencyPlanAndResponseCompleted).dutyApplies = .undetermined ↔
      platformOperator = .undetermined := by
  cases platformOperator <;> cases emergencyPlanAndResponseCompleted <;> decide

theorem art30_emergency_violation_iff (platformOperator emergencyPlanAndResponseCompleted : FactStatus) :
    (art30EmergencyResponse.expected platformOperator emergencyPlanAndResponseCompleted).violated = .established ↔
      platformOperator = .established ∧ emergencyPlanAndResponseCompleted = .negated := by
  cases platformOperator <;> cases emergencyPlanAndResponseCompleted <;> decide

theorem art30_emergency_violation_negated_iff (platformOperator emergencyPlanAndResponseCompleted : FactStatus) :
    (art30EmergencyResponse.expected platformOperator emergencyPlanAndResponseCompleted).violated = .negated ↔
      platformOperator = .negated ∨ emergencyPlanAndResponseCompleted = .established := by
  cases platformOperator <;> cases emergencyPlanAndResponseCompleted <;> decide

theorem art30_emergency_violation_undetermined_iff (platformOperator emergencyPlanAndResponseCompleted : FactStatus) :
    (art30EmergencyResponse.expected platformOperator emergencyPlanAndResponseCompleted).violated = .undetermined ↔
      platformOperator ≠ .negated ∧ emergencyPlanAndResponseCompleted ≠ .established ∧
        (platformOperator = .undetermined ∨ emergencyPlanAndResponseCompleted = .undetermined) := by
  cases platformOperator <;> cases emergencyPlanAndResponseCompleted <;> decide

theorem art30_emergency_boundaries :
    (art30EmergencyResponse.expected .established .negated).violated = .established ∧
    (art30EmergencyResponse.expected .established .established).violated = .negated ∧
    (art30EmergencyResponse.expected .negated .negated).violated = .negated ∧
    (art30EmergencyResponse.expected .established .negated).dutyApplies = .established := by
  decide

theorem art30_emergency_unknown_boundaries :
    (art30EmergencyResponse.expected .established .undetermined).violated = .undetermined ∧
    (art30EmergencyResponse.expected .undetermined .negated).violated = .undetermined ∧
    (art30EmergencyResponse.expected .undetermined .established).violated = .negated ∧
    (art30EmergencyResponse.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第33条：电子商务平台经营者持续公示平台服务协议和交易规则信息或者链接标识并保证便利完整阅览下载的义务与违反。 -/
@[legal_model] structure Art33RulesPublicityOutcome where
  /-- 持续公示平台服务协议和交易规则信息或者链接标识并保证便利、完整阅览下载的义务成立。 -/
  dutyApplies : FactStatus
  /-- 电子商务平台经营者未持续公示或者未保证经营者和消费者便利、完整地阅览和下载。 -/
  violated : FactStatus

@[legal_model] def art33RulesPublicity :
    LegalModel (FactStatus → FactStatus → Art33RulesPublicityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_052", "2019-01-01", 33, "1"⟩,
       "电子商务平台经营者应当在其首页显著位置持续公示平台服务协议和交易规则信息或者上述信息的链接标识，并保证经营者和消费者能够便利、完整地阅览和下载。"⟩
     methods := [.literal]
     conclusion := "电子商务平台经营者（`platformOperator`）负有在其首页显著位置持续公示平台服务协议和交易规则信息或者上述信息链接标识，并保证经营者和消费者能够便利、完整地阅览和下载的义务（`dutyApplies`）；义务成立而未持续公示或者未保证便利、完整阅览下载（`rulesPubliclyAccessible` 明确否定）时违反（`violated`）成立；义务成立而是否履行未定时未定。"
     scopeNote := "只核第33条平台服务协议和交易规则信息或者链接标识的持续公示与便利、完整阅览下载保障义务。是否持续公示、能否便利完整阅览下载作为外部事实提供；第32条制定平台服务协议和交易规则的原则、第34条修改规则的程序以及法律责任不在本模型展开。"
     externalFacts := [
       "主体为电子商务平台经营者",
       "在首页显著位置持续公示平台服务协议和交易规则信息或者链接标识，并保证经营者和消费者便利、完整地阅览和下载"
     ] },
   fun platformOperator rulesPubliclyAccessible =>
     { dutyApplies := platformOperator
       violated := platformOperator.and rulesPubliclyAccessible.not }⟩

theorem art33_duty_iff (platformOperator rulesPubliclyAccessible : FactStatus) :
    (art33RulesPublicity.expected platformOperator rulesPubliclyAccessible).dutyApplies = .established ↔
      platformOperator = .established := by
  cases platformOperator <;> cases rulesPubliclyAccessible <;> decide

theorem art33_duty_negated_iff (platformOperator rulesPubliclyAccessible : FactStatus) :
    (art33RulesPublicity.expected platformOperator rulesPubliclyAccessible).dutyApplies = .negated ↔
      platformOperator = .negated := by
  cases platformOperator <;> cases rulesPubliclyAccessible <;> decide

theorem art33_duty_undetermined_iff (platformOperator rulesPubliclyAccessible : FactStatus) :
    (art33RulesPublicity.expected platformOperator rulesPubliclyAccessible).dutyApplies = .undetermined ↔
      platformOperator = .undetermined := by
  cases platformOperator <;> cases rulesPubliclyAccessible <;> decide

theorem art33_violation_iff (platformOperator rulesPubliclyAccessible : FactStatus) :
    (art33RulesPublicity.expected platformOperator rulesPubliclyAccessible).violated = .established ↔
      platformOperator = .established ∧ rulesPubliclyAccessible = .negated := by
  cases platformOperator <;> cases rulesPubliclyAccessible <;> decide

theorem art33_violation_negated_iff (platformOperator rulesPubliclyAccessible : FactStatus) :
    (art33RulesPublicity.expected platformOperator rulesPubliclyAccessible).violated = .negated ↔
      platformOperator = .negated ∨ rulesPubliclyAccessible = .established := by
  cases platformOperator <;> cases rulesPubliclyAccessible <;> decide

theorem art33_violation_undetermined_iff (platformOperator rulesPubliclyAccessible : FactStatus) :
    (art33RulesPublicity.expected platformOperator rulesPubliclyAccessible).violated = .undetermined ↔
      platformOperator ≠ .negated ∧ rulesPubliclyAccessible ≠ .established ∧
        (platformOperator = .undetermined ∨ rulesPubliclyAccessible = .undetermined) := by
  cases platformOperator <;> cases rulesPubliclyAccessible <;> decide

theorem art33_boundaries :
    (art33RulesPublicity.expected .established .negated).violated = .established ∧
    (art33RulesPublicity.expected .established .established).violated = .negated ∧
    (art33RulesPublicity.expected .negated .negated).violated = .negated ∧
    (art33RulesPublicity.expected .established .negated).dutyApplies = .established := by
  decide

theorem art33_unknown_boundaries :
    (art33RulesPublicity.expected .established .undetermined).violated = .undetermined ∧
    (art33RulesPublicity.expected .undetermined .negated).violated = .undetermined ∧
    (art33RulesPublicity.expected .undetermined .established).violated = .negated ∧
    (art33RulesPublicity.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第35条：禁止利用服务协议、交易规则以及技术等手段对平台内经营者进行不合理限制、附加不合理条件或者收取不合理费用。 -/
@[legal_model] def art35UnreasonableRestrictions :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_052", "2019-01-01", 35, "1"⟩,
       "电子商务平台经营者不得利用服务协议、交易规则以及技术等手段，对平台内经营者在平台内的交易、交易价格以及与其他经营者的交易等进行不合理限制或者附加不合理条件，或者向平台内经营者收取不合理费用。"⟩
     methods := [.literal]
     conclusion := "电子商务平台经营者（`platformOperator`）、利用服务协议、交易规则以及技术等手段（`usesAgreementsRulesOrTechnology`）且对平台内经营者的交易、交易价格或者与其他经营者的交易等进行不合理限制、附加不合理条件或者收取不合理费用（`imposesUnreasonableRestrictionConditionOrFee`）均确认时，违反第35条禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第35条禁止利用服务协议、交易规则以及技术等手段对平台内经营者进行不合理限制、附加不合理条件或者收取不合理费用。是否利用协议、规则或者技术手段、限制或者收费是否不合理作为外部事实提供；平台内经营者与平台之间的合同争议以及法律责任不在本模型展开。"
     externalFacts := [
       "电子商务平台经营者利用服务协议、交易规则以及技术等手段",
       "对平台内经营者的交易、交易价格或者与其他经营者的交易等进行不合理限制、附加不合理条件或者收取不合理费用"
     ] },
   fun platformOperator usesAgreementsRulesOrTechnology imposesUnreasonableRestrictionConditionOrFee =>
     platformOperator.and (usesAgreementsRulesOrTechnology.and imposesUnreasonableRestrictionConditionOrFee)⟩

theorem art35_iff (platformOperator usesAgreementsRulesOrTechnology imposesUnreasonableRestrictionConditionOrFee : FactStatus) :
    art35UnreasonableRestrictions.expected platformOperator usesAgreementsRulesOrTechnology imposesUnreasonableRestrictionConditionOrFee = .established ↔
      platformOperator = .established ∧ usesAgreementsRulesOrTechnology = .established ∧ imposesUnreasonableRestrictionConditionOrFee = .established := by
  cases platformOperator <;> cases usesAgreementsRulesOrTechnology <;> cases imposesUnreasonableRestrictionConditionOrFee <;> decide

theorem art35_negated_iff (platformOperator usesAgreementsRulesOrTechnology imposesUnreasonableRestrictionConditionOrFee : FactStatus) :
    art35UnreasonableRestrictions.expected platformOperator usesAgreementsRulesOrTechnology imposesUnreasonableRestrictionConditionOrFee = .negated ↔
      platformOperator = .negated ∨ usesAgreementsRulesOrTechnology = .negated ∨ imposesUnreasonableRestrictionConditionOrFee = .negated := by
  cases platformOperator <;> cases usesAgreementsRulesOrTechnology <;> cases imposesUnreasonableRestrictionConditionOrFee <;> decide

theorem art35_undetermined_iff (platformOperator usesAgreementsRulesOrTechnology imposesUnreasonableRestrictionConditionOrFee : FactStatus) :
    art35UnreasonableRestrictions.expected platformOperator usesAgreementsRulesOrTechnology imposesUnreasonableRestrictionConditionOrFee = .undetermined ↔
      platformOperator ≠ .negated ∧ usesAgreementsRulesOrTechnology ≠ .negated ∧ imposesUnreasonableRestrictionConditionOrFee ≠ .negated ∧
        (platformOperator = .undetermined ∨ usesAgreementsRulesOrTechnology = .undetermined ∨ imposesUnreasonableRestrictionConditionOrFee = .undetermined) := by
  cases platformOperator <;> cases usesAgreementsRulesOrTechnology <;> cases imposesUnreasonableRestrictionConditionOrFee <;> decide

theorem art35_boundaries :
    art35UnreasonableRestrictions.expected .established .established .established = .established ∧
    art35UnreasonableRestrictions.expected .established .negated .established = .negated ∧
    art35UnreasonableRestrictions.expected .negated .established .established = .negated ∧
    art35UnreasonableRestrictions.expected .established .established .negated = .negated := by
  decide

theorem art35_unknown_boundaries :
    art35UnreasonableRestrictions.expected .established .undetermined .established = .undetermined ∧
    art35UnreasonableRestrictions.expected .undetermined .established .established = .undetermined ∧
    art35UnreasonableRestrictions.expected .negated .undetermined .undetermined = .negated ∧
    art35UnreasonableRestrictions.expected .undetermined .undetermined .undetermined = .undetermined := by
  decide

/-- 第36条：电子商务平台经营者对平台内经营者实施警示、暂停或者终止服务等措施时及时公示的义务与违反。 -/
@[legal_model] structure Art36MeasurePublicityOutcome where
  /-- 实施警示、暂停或者终止服务等措施时及时公示的义务成立。 -/
  dutyApplies : FactStatus
  /-- 电子商务平台经营者实施上述措施而未及时公示。 -/
  violated : FactStatus

@[legal_model] def art36MeasurePublicity :
    LegalModel (FactStatus → FactStatus → Art36MeasurePublicityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_052", "2019-01-01", 36, "1"⟩,
       "电子商务平台经营者依据平台服务协议和交易规则对平台内经营者违反法律、法规的行为实施警示、暂停或者终止服务等措施的，应当及时公示。"⟩
     methods := [.literal]
     conclusion := "电子商务平台经营者依据平台服务协议和交易规则对平台内经营者违反法律、法规的行为实施警示、暂停或者终止服务等措施（`takesMeasuresAgainstViolatingOperator`）时，及时公示的义务（`dutyApplies`）成立；义务成立而未及时公示（`measuresPubliclyDisclosedTimely` 明确否定）时违反（`violated`）成立；义务成立而是否公示未定时未定。"
     scopeNote := "只核第36条对平台内经营者实施警示、暂停或者终止服务等措施时的及时公示义务。是否实施该等措施、是否及时公示作为外部事实提供；采取措施的事实依据与平台内经营者的救济程序不在本模型展开。"
     externalFacts := [
       "电子商务平台经营者依据平台服务协议和交易规则对平台内经营者违反法律、法规的行为实施警示、暂停或者终止服务等措施",
       "及时公示所采取的措施"
     ] },
   fun takesMeasuresAgainstViolatingOperator measuresPubliclyDisclosedTimely =>
     { dutyApplies := takesMeasuresAgainstViolatingOperator
       violated := takesMeasuresAgainstViolatingOperator.and measuresPubliclyDisclosedTimely.not }⟩

theorem art36_duty_iff (takesMeasuresAgainstViolatingOperator measuresPubliclyDisclosedTimely : FactStatus) :
    (art36MeasurePublicity.expected takesMeasuresAgainstViolatingOperator measuresPubliclyDisclosedTimely).dutyApplies = .established ↔
      takesMeasuresAgainstViolatingOperator = .established := by
  cases takesMeasuresAgainstViolatingOperator <;> cases measuresPubliclyDisclosedTimely <;> decide

theorem art36_duty_negated_iff (takesMeasuresAgainstViolatingOperator measuresPubliclyDisclosedTimely : FactStatus) :
    (art36MeasurePublicity.expected takesMeasuresAgainstViolatingOperator measuresPubliclyDisclosedTimely).dutyApplies = .negated ↔
      takesMeasuresAgainstViolatingOperator = .negated := by
  cases takesMeasuresAgainstViolatingOperator <;> cases measuresPubliclyDisclosedTimely <;> decide

theorem art36_duty_undetermined_iff (takesMeasuresAgainstViolatingOperator measuresPubliclyDisclosedTimely : FactStatus) :
    (art36MeasurePublicity.expected takesMeasuresAgainstViolatingOperator measuresPubliclyDisclosedTimely).dutyApplies = .undetermined ↔
      takesMeasuresAgainstViolatingOperator = .undetermined := by
  cases takesMeasuresAgainstViolatingOperator <;> cases measuresPubliclyDisclosedTimely <;> decide

theorem art36_violation_iff (takesMeasuresAgainstViolatingOperator measuresPubliclyDisclosedTimely : FactStatus) :
    (art36MeasurePublicity.expected takesMeasuresAgainstViolatingOperator measuresPubliclyDisclosedTimely).violated = .established ↔
      takesMeasuresAgainstViolatingOperator = .established ∧ measuresPubliclyDisclosedTimely = .negated := by
  cases takesMeasuresAgainstViolatingOperator <;> cases measuresPubliclyDisclosedTimely <;> decide

theorem art36_violation_negated_iff (takesMeasuresAgainstViolatingOperator measuresPubliclyDisclosedTimely : FactStatus) :
    (art36MeasurePublicity.expected takesMeasuresAgainstViolatingOperator measuresPubliclyDisclosedTimely).violated = .negated ↔
      takesMeasuresAgainstViolatingOperator = .negated ∨ measuresPubliclyDisclosedTimely = .established := by
  cases takesMeasuresAgainstViolatingOperator <;> cases measuresPubliclyDisclosedTimely <;> decide

theorem art36_violation_undetermined_iff (takesMeasuresAgainstViolatingOperator measuresPubliclyDisclosedTimely : FactStatus) :
    (art36MeasurePublicity.expected takesMeasuresAgainstViolatingOperator measuresPubliclyDisclosedTimely).violated = .undetermined ↔
      takesMeasuresAgainstViolatingOperator ≠ .negated ∧ measuresPubliclyDisclosedTimely ≠ .established ∧
        (takesMeasuresAgainstViolatingOperator = .undetermined ∨ measuresPubliclyDisclosedTimely = .undetermined) := by
  cases takesMeasuresAgainstViolatingOperator <;> cases measuresPubliclyDisclosedTimely <;> decide

theorem art36_boundaries :
    (art36MeasurePublicity.expected .established .negated).violated = .established ∧
    (art36MeasurePublicity.expected .established .established).violated = .negated ∧
    (art36MeasurePublicity.expected .negated .negated).violated = .negated ∧
    (art36MeasurePublicity.expected .established .negated).dutyApplies = .established := by
  decide

theorem art36_unknown_boundaries :
    (art36MeasurePublicity.expected .established .undetermined).violated = .undetermined ∧
    (art36MeasurePublicity.expected .undetermined .negated).violated = .undetermined ∧
    (art36MeasurePublicity.expected .undetermined .established).violated = .negated ∧
    (art36MeasurePublicity.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第37条第1款：电子商务平台经营者开展自营业务时以显著方式区分标记自营业务与平台内经营者业务的义务与违反。 -/
@[legal_model] structure Art37SelfOperatedMarkingOutcome where
  /-- 开展自营业务时以显著方式区分标记自营业务和平台内经营者业务的义务成立。 -/
  dutyApplies : FactStatus
  /-- 电子商务平台经营者开展自营业务而未以显著方式区分标记或者误导消费者。 -/
  violated : FactStatus

@[legal_model] def art37SelfOperatedMarking :
    LegalModel (FactStatus → FactStatus → Art37SelfOperatedMarkingOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_052", "2019-01-01", 37, "1"⟩,
       "电子商务平台经营者在其平台上开展自营业务的，应当以显著方式区分标记自营业务和平台内经营者开展的业务，不得误导消费者。"⟩
     methods := [.literal]
     conclusion := "电子商务平台经营者在其平台上开展自营业务（`conductsSelfOperatedBusiness`）时，以显著方式区分标记自营业务和平台内经营者开展的业务、不得误导消费者的义务（`dutyApplies`）成立；义务成立而未以显著方式区分标记或者误导消费者（`marksSelfOperatedDistinctly` 明确否定）时违反（`violated`）成立；义务成立而是否标记未定时未定。"
     scopeNote := "只核第37条第1款自营业务与平台内经营者业务的显著方式区分标记义务。是否开展自营业务、是否以显著方式区分标记并且未误导消费者作为外部事实提供；第37条第2款标记为自营业务的民事责任不在本模型展开；其他条款的责任不在本模型展开。"
     externalFacts := [
       "电子商务平台经营者在其平台上开展自营业务",
       "以显著方式区分标记自营业务和平台内经营者开展的业务，且未误导消费者"
     ] },
   fun conductsSelfOperatedBusiness marksSelfOperatedDistinctly =>
     { dutyApplies := conductsSelfOperatedBusiness
       violated := conductsSelfOperatedBusiness.and marksSelfOperatedDistinctly.not }⟩

theorem art37_duty_iff (conductsSelfOperatedBusiness marksSelfOperatedDistinctly : FactStatus) :
    (art37SelfOperatedMarking.expected conductsSelfOperatedBusiness marksSelfOperatedDistinctly).dutyApplies = .established ↔
      conductsSelfOperatedBusiness = .established := by
  cases conductsSelfOperatedBusiness <;> cases marksSelfOperatedDistinctly <;> decide

theorem art37_duty_negated_iff (conductsSelfOperatedBusiness marksSelfOperatedDistinctly : FactStatus) :
    (art37SelfOperatedMarking.expected conductsSelfOperatedBusiness marksSelfOperatedDistinctly).dutyApplies = .negated ↔
      conductsSelfOperatedBusiness = .negated := by
  cases conductsSelfOperatedBusiness <;> cases marksSelfOperatedDistinctly <;> decide

theorem art37_duty_undetermined_iff (conductsSelfOperatedBusiness marksSelfOperatedDistinctly : FactStatus) :
    (art37SelfOperatedMarking.expected conductsSelfOperatedBusiness marksSelfOperatedDistinctly).dutyApplies = .undetermined ↔
      conductsSelfOperatedBusiness = .undetermined := by
  cases conductsSelfOperatedBusiness <;> cases marksSelfOperatedDistinctly <;> decide

theorem art37_violation_iff (conductsSelfOperatedBusiness marksSelfOperatedDistinctly : FactStatus) :
    (art37SelfOperatedMarking.expected conductsSelfOperatedBusiness marksSelfOperatedDistinctly).violated = .established ↔
      conductsSelfOperatedBusiness = .established ∧ marksSelfOperatedDistinctly = .negated := by
  cases conductsSelfOperatedBusiness <;> cases marksSelfOperatedDistinctly <;> decide

theorem art37_violation_negated_iff (conductsSelfOperatedBusiness marksSelfOperatedDistinctly : FactStatus) :
    (art37SelfOperatedMarking.expected conductsSelfOperatedBusiness marksSelfOperatedDistinctly).violated = .negated ↔
      conductsSelfOperatedBusiness = .negated ∨ marksSelfOperatedDistinctly = .established := by
  cases conductsSelfOperatedBusiness <;> cases marksSelfOperatedDistinctly <;> decide

theorem art37_violation_undetermined_iff (conductsSelfOperatedBusiness marksSelfOperatedDistinctly : FactStatus) :
    (art37SelfOperatedMarking.expected conductsSelfOperatedBusiness marksSelfOperatedDistinctly).violated = .undetermined ↔
      conductsSelfOperatedBusiness ≠ .negated ∧ marksSelfOperatedDistinctly ≠ .established ∧
        (conductsSelfOperatedBusiness = .undetermined ∨ marksSelfOperatedDistinctly = .undetermined) := by
  cases conductsSelfOperatedBusiness <;> cases marksSelfOperatedDistinctly <;> decide

theorem art37_boundaries :
    (art37SelfOperatedMarking.expected .established .negated).violated = .established ∧
    (art37SelfOperatedMarking.expected .established .established).violated = .negated ∧
    (art37SelfOperatedMarking.expected .negated .negated).violated = .negated ∧
    (art37SelfOperatedMarking.expected .established .negated).dutyApplies = .established := by
  decide

theorem art37_unknown_boundaries :
    (art37SelfOperatedMarking.expected .established .undetermined).violated = .undetermined ∧
    (art37SelfOperatedMarking.expected .undetermined .negated).violated = .undetermined ∧
    (art37SelfOperatedMarking.expected .undetermined .established).violated = .negated ∧
    (art37SelfOperatedMarking.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第16条提前公示的期限：三十日。 -/
@[legal_auxiliary "第16条自行终止从事电子商务前持续公示有关信息的提前期限为三十日"]
def art16AdvanceNoticeDays : Nat := 30

theorem art16_advance_notice_days_literal :
    art16AdvanceNoticeDays = 30 ∧
      (art16TerminationNotice.expected .established .negated).violated = .established := by
  decide

end CnLaw.Semantics.Economic.ECommerce.OperatorAndPlatformDuties
