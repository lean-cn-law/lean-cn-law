import CnLaw.Kernel.LegalModel.Attributes

/-!
# 个人信息保护法：告知、保存期限、公开与已公开个人信息处理

《中华人民共和国个人信息保护法》（`cn_05_064`，2021-11-01 施行）第17条、第18条、第19条、
第25条、第26条、第27条的语义模型。
每个模型只覆盖条文的一个义务、禁止结构，三态取值采用强 Kleene 逻辑，具体边界由定理逐格锁定。
-/

namespace CnLaw.Semantics.PersonalInformation.ProcessingRules

open CnLaw CnLaw.Organization


/-- 第17条第1款：处理个人信息前的告知义务与违反。 -/
@[legal_model] structure Art17NoticeOutcome where
  /-- 处理个人信息前的告知义务成立。 -/
  dutyApplies : FactStatus
  /-- 处理个人信息前未依法告知第17条第1款所列事项。 -/
  violated : FactStatus

@[legal_model] def art17Notice :
    LegalModel (FactStatus → FactStatus → Art17NoticeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 17, "1"⟩,
       "个人信息处理者在处理个人信息前，应当以显著方式、清晰易懂的语言真实、准确、完整地向个人告知下列事项：（一）个人信息处理者的名称或者姓名和联系方式；（二）个人信息的处理目的、处理方式，处理的个人信息种类、保存期限；（三）个人行使本法规定权利的方式和程序；（四）法律、行政法规规定应当告知的其他事项。"⟩
     methods := [.literal]
     conclusion := "处理个人信息前（`processesPersonalInfo`）时，以显著方式、清晰易懂的语言真实、准确、完整地向个人告知第17条第1款所列事项的义务（`dutyApplies`）成立；义务成立而未以显著方式、清晰易懂的语言真实、准确、完整地告知（`informsArticle17ItemsProminentlyClearlyTrulyCompletely` 明确否定）时违反（`violated`）成立；义务成立而告知是否符合要求未定时未定。"
     scopeNote := "只核第17条第1款处理个人信息前的告知义务。处理者是否在处理个人信息前、是否以显著方式、清晰易懂的语言真实、准确、完整地告知第17条第1款所列事项作为外部事实提供；第17条第2款变更告知、第3款处理规则公开不在本模型展开；第18条法定免告知情形不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "个人信息处理者在处理个人信息前向个人告知第17条第1款所列事项",
       "告知以显著方式、清晰易懂的语言，真实、准确、完整地进行"
     ] },
   fun processesPersonalInfo informsArticle17ItemsProminentlyClearlyTrulyCompletely =>
     { dutyApplies := processesPersonalInfo
       violated := processesPersonalInfo.and informsArticle17ItemsProminentlyClearlyTrulyCompletely.not }⟩

theorem art17_duty_iff (processesPersonalInfo informsArticle17ItemsProminentlyClearlyTrulyCompletely : FactStatus) :
    (art17Notice.expected processesPersonalInfo informsArticle17ItemsProminentlyClearlyTrulyCompletely).dutyApplies = .established ↔
      processesPersonalInfo = .established := by
  cases processesPersonalInfo <;> cases informsArticle17ItemsProminentlyClearlyTrulyCompletely <;> decide

theorem art17_duty_negated_iff (processesPersonalInfo informsArticle17ItemsProminentlyClearlyTrulyCompletely : FactStatus) :
    (art17Notice.expected processesPersonalInfo informsArticle17ItemsProminentlyClearlyTrulyCompletely).dutyApplies = .negated ↔
      processesPersonalInfo = .negated := by
  cases processesPersonalInfo <;> cases informsArticle17ItemsProminentlyClearlyTrulyCompletely <;> decide

theorem art17_duty_undetermined_iff (processesPersonalInfo informsArticle17ItemsProminentlyClearlyTrulyCompletely : FactStatus) :
    (art17Notice.expected processesPersonalInfo informsArticle17ItemsProminentlyClearlyTrulyCompletely).dutyApplies = .undetermined ↔
      processesPersonalInfo = .undetermined := by
  cases processesPersonalInfo <;> cases informsArticle17ItemsProminentlyClearlyTrulyCompletely <;> decide

theorem art17_violation_iff (processesPersonalInfo informsArticle17ItemsProminentlyClearlyTrulyCompletely : FactStatus) :
    (art17Notice.expected processesPersonalInfo informsArticle17ItemsProminentlyClearlyTrulyCompletely).violated = .established ↔
      processesPersonalInfo = .established ∧ informsArticle17ItemsProminentlyClearlyTrulyCompletely = .negated := by
  cases processesPersonalInfo <;> cases informsArticle17ItemsProminentlyClearlyTrulyCompletely <;> decide

theorem art17_violation_negated_iff (processesPersonalInfo informsArticle17ItemsProminentlyClearlyTrulyCompletely : FactStatus) :
    (art17Notice.expected processesPersonalInfo informsArticle17ItemsProminentlyClearlyTrulyCompletely).violated = .negated ↔
      processesPersonalInfo = .negated ∨ informsArticle17ItemsProminentlyClearlyTrulyCompletely = .established := by
  cases processesPersonalInfo <;> cases informsArticle17ItemsProminentlyClearlyTrulyCompletely <;> decide

theorem art17_violation_undetermined_iff (processesPersonalInfo informsArticle17ItemsProminentlyClearlyTrulyCompletely : FactStatus) :
    (art17Notice.expected processesPersonalInfo informsArticle17ItemsProminentlyClearlyTrulyCompletely).violated = .undetermined ↔
      processesPersonalInfo ≠ .negated ∧ informsArticle17ItemsProminentlyClearlyTrulyCompletely ≠ .established ∧
        (processesPersonalInfo = .undetermined ∨ informsArticle17ItemsProminentlyClearlyTrulyCompletely = .undetermined) := by
  cases processesPersonalInfo <;> cases informsArticle17ItemsProminentlyClearlyTrulyCompletely <;> decide

theorem art17_boundaries :
    (art17Notice.expected .established .negated).violated = .established ∧
    (art17Notice.expected .established .established).violated = .negated ∧
    (art17Notice.expected .negated .negated).violated = .negated ∧
    (art17Notice.expected .established .negated).dutyApplies = .established := by
  decide

theorem art17_unknown_boundaries :
    (art17Notice.expected .established .undetermined).violated = .undetermined ∧
    (art17Notice.expected .undetermined .negated).violated = .undetermined ∧
    (art17Notice.expected .undetermined .established).violated = .negated ∧
    (art17Notice.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第17条第2款：告知事项变更时的变更部分告知义务与违反。 -/
@[legal_model] structure Art17ChangesOutcome where
  /-- 告知事项变更时的变更部分告知义务成立。 -/
  dutyApplies : FactStatus
  /-- 告知事项变更时未将变更部分告知个人。 -/
  violated : FactStatus

@[legal_model] def art17Changes :
    LegalModel (FactStatus → FactStatus → Art17ChangesOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 17, "2"⟩,
       "前款规定事项发生变更的，应当将变更部分告知个人。"⟩
     methods := [.literal]
     conclusion := "第17条第1款规定事项发生变更（`article17ItemsChanged`）时，将变更部分告知个人的义务（`dutyApplies`）成立；义务成立而未将变更部分告知个人（`informsChangedParts` 明确否定）时违反（`violated`）成立；义务成立而是否告知变更部分未定时未定。"
     scopeNote := "只核第17条第2款事项变更时的变更部分告知义务。第17条第1款规定事项是否发生变更、是否将变更部分告知个人作为外部事实提供；第17条第1款初始告知与第3款处理规则公开不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "第17条第1款规定事项发生变更",
       "将变更部分告知个人"
     ] },
   fun article17ItemsChanged informsChangedParts =>
     { dutyApplies := article17ItemsChanged
       violated := article17ItemsChanged.and informsChangedParts.not }⟩

theorem art17_change_duty_iff (article17ItemsChanged informsChangedParts : FactStatus) :
    (art17Changes.expected article17ItemsChanged informsChangedParts).dutyApplies = .established ↔
      article17ItemsChanged = .established := by
  cases article17ItemsChanged <;> cases informsChangedParts <;> decide

theorem art17_change_duty_negated_iff (article17ItemsChanged informsChangedParts : FactStatus) :
    (art17Changes.expected article17ItemsChanged informsChangedParts).dutyApplies = .negated ↔
      article17ItemsChanged = .negated := by
  cases article17ItemsChanged <;> cases informsChangedParts <;> decide

theorem art17_change_duty_undetermined_iff (article17ItemsChanged informsChangedParts : FactStatus) :
    (art17Changes.expected article17ItemsChanged informsChangedParts).dutyApplies = .undetermined ↔
      article17ItemsChanged = .undetermined := by
  cases article17ItemsChanged <;> cases informsChangedParts <;> decide

theorem art17_change_violation_iff (article17ItemsChanged informsChangedParts : FactStatus) :
    (art17Changes.expected article17ItemsChanged informsChangedParts).violated = .established ↔
      article17ItemsChanged = .established ∧ informsChangedParts = .negated := by
  cases article17ItemsChanged <;> cases informsChangedParts <;> decide

theorem art17_change_violation_negated_iff (article17ItemsChanged informsChangedParts : FactStatus) :
    (art17Changes.expected article17ItemsChanged informsChangedParts).violated = .negated ↔
      article17ItemsChanged = .negated ∨ informsChangedParts = .established := by
  cases article17ItemsChanged <;> cases informsChangedParts <;> decide

theorem art17_change_violation_undetermined_iff (article17ItemsChanged informsChangedParts : FactStatus) :
    (art17Changes.expected article17ItemsChanged informsChangedParts).violated = .undetermined ↔
      article17ItemsChanged ≠ .negated ∧ informsChangedParts ≠ .established ∧
        (article17ItemsChanged = .undetermined ∨ informsChangedParts = .undetermined) := by
  cases article17ItemsChanged <;> cases informsChangedParts <;> decide

theorem art17_change_boundaries :
    (art17Changes.expected .established .negated).violated = .established ∧
    (art17Changes.expected .established .established).violated = .negated ∧
    (art17Changes.expected .negated .negated).violated = .negated ∧
    (art17Changes.expected .established .negated).dutyApplies = .established := by
  decide

theorem art17_change_unknown_boundaries :
    (art17Changes.expected .established .undetermined).violated = .undetermined ∧
    (art17Changes.expected .undetermined .negated).violated = .undetermined ∧
    (art17Changes.expected .undetermined .established).violated = .negated ∧
    (art17Changes.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第17条第3款：通过处理规则告知时的规则公开与查阅保存义务与违反。 -/
@[legal_model] structure Art17RulesOutcome where
  /-- 通过处理规则告知时的规则公开与查阅保存义务成立。 -/
  dutyApplies : FactStatus
  /-- 通过处理规则告知而处理规则未公开或者不便于查阅和保存。 -/
  violated : FactStatus

@[legal_model] def art17Rules :
    LegalModel (FactStatus → FactStatus → Art17RulesOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 17, "3"⟩,
       "个人信息处理者通过制定个人信息处理规则的方式告知第一款规定事项的，处理规则应当公开，并且便于查阅和保存。"⟩
     methods := [.literal]
     conclusion := "通过制定个人信息处理规则的方式告知第17条第1款规定事项（`informsThroughProcessingRules`）时，处理规则公开并且便于查阅和保存的义务（`dutyApplies`）成立；义务成立而处理规则未公开或者不便于查阅和保存（`rulesPublicAccessibleAndPreservable` 明确否定）时违反（`violated`）成立；义务成立而处理规则是否公开、便于查阅和保存未定时未定。"
     scopeNote := "只核第17条第3款通过处理规则告知时的规则公开与查阅保存义务。处理者是否通过制定个人信息处理规则的方式告知、处理规则是否公开并便于查阅和保存作为外部事实提供；第17条第1款、第2款的其他告知要求不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "通过制定个人信息处理规则的方式告知第17条第1款规定事项",
       "处理规则公开，并且便于查阅和保存"
     ] },
   fun informsThroughProcessingRules rulesPublicAccessibleAndPreservable =>
     { dutyApplies := informsThroughProcessingRules
       violated := informsThroughProcessingRules.and rulesPublicAccessibleAndPreservable.not }⟩

theorem art17_rules_duty_iff (informsThroughProcessingRules rulesPublicAccessibleAndPreservable : FactStatus) :
    (art17Rules.expected informsThroughProcessingRules rulesPublicAccessibleAndPreservable).dutyApplies = .established ↔
      informsThroughProcessingRules = .established := by
  cases informsThroughProcessingRules <;> cases rulesPublicAccessibleAndPreservable <;> decide

theorem art17_rules_duty_negated_iff (informsThroughProcessingRules rulesPublicAccessibleAndPreservable : FactStatus) :
    (art17Rules.expected informsThroughProcessingRules rulesPublicAccessibleAndPreservable).dutyApplies = .negated ↔
      informsThroughProcessingRules = .negated := by
  cases informsThroughProcessingRules <;> cases rulesPublicAccessibleAndPreservable <;> decide

theorem art17_rules_duty_undetermined_iff (informsThroughProcessingRules rulesPublicAccessibleAndPreservable : FactStatus) :
    (art17Rules.expected informsThroughProcessingRules rulesPublicAccessibleAndPreservable).dutyApplies = .undetermined ↔
      informsThroughProcessingRules = .undetermined := by
  cases informsThroughProcessingRules <;> cases rulesPublicAccessibleAndPreservable <;> decide

theorem art17_rules_violation_iff (informsThroughProcessingRules rulesPublicAccessibleAndPreservable : FactStatus) :
    (art17Rules.expected informsThroughProcessingRules rulesPublicAccessibleAndPreservable).violated = .established ↔
      informsThroughProcessingRules = .established ∧ rulesPublicAccessibleAndPreservable = .negated := by
  cases informsThroughProcessingRules <;> cases rulesPublicAccessibleAndPreservable <;> decide

theorem art17_rules_violation_negated_iff (informsThroughProcessingRules rulesPublicAccessibleAndPreservable : FactStatus) :
    (art17Rules.expected informsThroughProcessingRules rulesPublicAccessibleAndPreservable).violated = .negated ↔
      informsThroughProcessingRules = .negated ∨ rulesPublicAccessibleAndPreservable = .established := by
  cases informsThroughProcessingRules <;> cases rulesPublicAccessibleAndPreservable <;> decide

theorem art17_rules_violation_undetermined_iff (informsThroughProcessingRules rulesPublicAccessibleAndPreservable : FactStatus) :
    (art17Rules.expected informsThroughProcessingRules rulesPublicAccessibleAndPreservable).violated = .undetermined ↔
      informsThroughProcessingRules ≠ .negated ∧ rulesPublicAccessibleAndPreservable ≠ .established ∧
        (informsThroughProcessingRules = .undetermined ∨ rulesPublicAccessibleAndPreservable = .undetermined) := by
  cases informsThroughProcessingRules <;> cases rulesPublicAccessibleAndPreservable <;> decide

theorem art17_rules_boundaries :
    (art17Rules.expected .established .negated).violated = .established ∧
    (art17Rules.expected .established .established).violated = .negated ∧
    (art17Rules.expected .negated .negated).violated = .negated ∧
    (art17Rules.expected .established .negated).dutyApplies = .established := by
  decide

theorem art17_rules_unknown_boundaries :
    (art17Rules.expected .established .undetermined).violated = .undetermined ∧
    (art17Rules.expected .undetermined .negated).violated = .undetermined ∧
    (art17Rules.expected .undetermined .established).violated = .negated ∧
    (art17Rules.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第18条第1款：法定保密或者不需要告知情形下不告知的边界。 -/
@[legal_model] structure Art18ExemptionOutcome where
  /-- 未告知时法定保密或者不需要告知情形的边界成立。 -/
  dutyApplies : FactStatus
  /-- 未告知第17条第1款规定事项且不存在法定应当保密或者不需要告知情形。 -/
  violated : FactStatus

@[legal_model] def art18Exemption :
    LegalModel (FactStatus → FactStatus → Art18ExemptionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 18, "1"⟩,
       "个人信息处理者处理个人信息，有法律、行政法规规定应当保密或者不需要告知的情形的，可以不向个人告知前条第一款规定的事项。"⟩
     methods := [.literal]
     conclusion := "未向个人告知第17条第1款规定事项（`doesNotInformArticle17Items`）时，存在法律、行政法规规定应当保密或者不需要告知情形（`confidentialityOrNoNoticeRequiredByLaw`）的，不违反第18条第1款；该情形明确否定的，违反第18条第1款成立；未告知且该情形未定时未定。"
     scopeNote := "只核第18条第1款不告知第17条第1款规定事项的法定例外边界。是否未告知前条第一款规定事项、是否存在法律、行政法规规定应当保密或者不需要告知的情形作为外部事实提供；第17条第1款告知义务本体不在本模型重复；第18条第2款紧急情况后的及时告知不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "未向个人告知第17条第1款规定事项",
       "存在法律、行政法规规定应当保密或者不需要告知的情形"
     ] },
   fun doesNotInformArticle17Items confidentialityOrNoNoticeRequiredByLaw =>
     { dutyApplies := doesNotInformArticle17Items
       violated := doesNotInformArticle17Items.and confidentialityOrNoNoticeRequiredByLaw.not }⟩

theorem art18_exemption_duty_iff (doesNotInformArticle17Items confidentialityOrNoNoticeRequiredByLaw : FactStatus) :
    (art18Exemption.expected doesNotInformArticle17Items confidentialityOrNoNoticeRequiredByLaw).dutyApplies = .established ↔
      doesNotInformArticle17Items = .established := by
  cases doesNotInformArticle17Items <;> cases confidentialityOrNoNoticeRequiredByLaw <;> decide

theorem art18_exemption_duty_negated_iff (doesNotInformArticle17Items confidentialityOrNoNoticeRequiredByLaw : FactStatus) :
    (art18Exemption.expected doesNotInformArticle17Items confidentialityOrNoNoticeRequiredByLaw).dutyApplies = .negated ↔
      doesNotInformArticle17Items = .negated := by
  cases doesNotInformArticle17Items <;> cases confidentialityOrNoNoticeRequiredByLaw <;> decide

theorem art18_exemption_duty_undetermined_iff (doesNotInformArticle17Items confidentialityOrNoNoticeRequiredByLaw : FactStatus) :
    (art18Exemption.expected doesNotInformArticle17Items confidentialityOrNoNoticeRequiredByLaw).dutyApplies = .undetermined ↔
      doesNotInformArticle17Items = .undetermined := by
  cases doesNotInformArticle17Items <;> cases confidentialityOrNoNoticeRequiredByLaw <;> decide

theorem art18_exemption_violation_iff (doesNotInformArticle17Items confidentialityOrNoNoticeRequiredByLaw : FactStatus) :
    (art18Exemption.expected doesNotInformArticle17Items confidentialityOrNoNoticeRequiredByLaw).violated = .established ↔
      doesNotInformArticle17Items = .established ∧ confidentialityOrNoNoticeRequiredByLaw = .negated := by
  cases doesNotInformArticle17Items <;> cases confidentialityOrNoNoticeRequiredByLaw <;> decide

theorem art18_exemption_violation_negated_iff (doesNotInformArticle17Items confidentialityOrNoNoticeRequiredByLaw : FactStatus) :
    (art18Exemption.expected doesNotInformArticle17Items confidentialityOrNoNoticeRequiredByLaw).violated = .negated ↔
      doesNotInformArticle17Items = .negated ∨ confidentialityOrNoNoticeRequiredByLaw = .established := by
  cases doesNotInformArticle17Items <;> cases confidentialityOrNoNoticeRequiredByLaw <;> decide

theorem art18_exemption_violation_undetermined_iff (doesNotInformArticle17Items confidentialityOrNoNoticeRequiredByLaw : FactStatus) :
    (art18Exemption.expected doesNotInformArticle17Items confidentialityOrNoNoticeRequiredByLaw).violated = .undetermined ↔
      doesNotInformArticle17Items ≠ .negated ∧ confidentialityOrNoNoticeRequiredByLaw ≠ .established ∧
        (doesNotInformArticle17Items = .undetermined ∨ confidentialityOrNoNoticeRequiredByLaw = .undetermined) := by
  cases doesNotInformArticle17Items <;> cases confidentialityOrNoNoticeRequiredByLaw <;> decide

theorem art18_exemption_boundaries :
    (art18Exemption.expected .established .negated).violated = .established ∧
    (art18Exemption.expected .established .established).violated = .negated ∧
    (art18Exemption.expected .negated .negated).violated = .negated ∧
    (art18Exemption.expected .established .negated).dutyApplies = .established := by
  decide

theorem art18_exemption_unknown_boundaries :
    (art18Exemption.expected .established .undetermined).violated = .undetermined ∧
    (art18Exemption.expected .undetermined .negated).violated = .undetermined ∧
    (art18Exemption.expected .undetermined .established).violated = .negated ∧
    (art18Exemption.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第18条第2款：紧急情况消除后的及时告知义务与违反。 -/
@[legal_model] structure Art18EmergencyOutcome where
  /-- 紧急情况消除后的及时告知义务成立。 -/
  dutyApplies : FactStatus
  /-- 紧急情况消除后未及时告知。 -/
  violated : FactStatus

@[legal_model] def art18Emergency :
    LegalModel (FactStatus → FactStatus → Art18EmergencyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 18, "2"⟩,
       "紧急情况下为保护自然人的生命健康和财产安全无法及时向个人告知的，个人信息处理者应当在紧急情况消除后及时告知。"⟩
     methods := [.literal]
     conclusion := "紧急情况下为保护自然人的生命健康和财产安全无法及时向个人告知（`emergencyPreventsTimelyNotice`）时，在紧急情况消除后及时告知的义务（`dutyApplies`）成立；义务成立而未在紧急情况消除后及时告知（`informsAfterEmergencyEnds` 明确否定）时违反（`violated`）成立；义务成立而是否及时告知未定时未定。"
     scopeNote := "只核第18条第2款紧急情况消除后的及时告知义务。是否处于紧急情况且无法及时告知、是否在紧急情况消除后及时告知作为外部事实提供；第18条第1款法定免告知情形不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "紧急情况下为保护自然人的生命健康和财产安全无法及时向个人告知",
       "在紧急情况消除后及时告知"
     ] },
   fun emergencyPreventsTimelyNotice informsAfterEmergencyEnds =>
     { dutyApplies := emergencyPreventsTimelyNotice
       violated := emergencyPreventsTimelyNotice.and informsAfterEmergencyEnds.not }⟩

theorem art18_emergency_duty_iff (emergencyPreventsTimelyNotice informsAfterEmergencyEnds : FactStatus) :
    (art18Emergency.expected emergencyPreventsTimelyNotice informsAfterEmergencyEnds).dutyApplies = .established ↔
      emergencyPreventsTimelyNotice = .established := by
  cases emergencyPreventsTimelyNotice <;> cases informsAfterEmergencyEnds <;> decide

theorem art18_emergency_duty_negated_iff (emergencyPreventsTimelyNotice informsAfterEmergencyEnds : FactStatus) :
    (art18Emergency.expected emergencyPreventsTimelyNotice informsAfterEmergencyEnds).dutyApplies = .negated ↔
      emergencyPreventsTimelyNotice = .negated := by
  cases emergencyPreventsTimelyNotice <;> cases informsAfterEmergencyEnds <;> decide

theorem art18_emergency_duty_undetermined_iff (emergencyPreventsTimelyNotice informsAfterEmergencyEnds : FactStatus) :
    (art18Emergency.expected emergencyPreventsTimelyNotice informsAfterEmergencyEnds).dutyApplies = .undetermined ↔
      emergencyPreventsTimelyNotice = .undetermined := by
  cases emergencyPreventsTimelyNotice <;> cases informsAfterEmergencyEnds <;> decide

theorem art18_emergency_violation_iff (emergencyPreventsTimelyNotice informsAfterEmergencyEnds : FactStatus) :
    (art18Emergency.expected emergencyPreventsTimelyNotice informsAfterEmergencyEnds).violated = .established ↔
      emergencyPreventsTimelyNotice = .established ∧ informsAfterEmergencyEnds = .negated := by
  cases emergencyPreventsTimelyNotice <;> cases informsAfterEmergencyEnds <;> decide

theorem art18_emergency_violation_negated_iff (emergencyPreventsTimelyNotice informsAfterEmergencyEnds : FactStatus) :
    (art18Emergency.expected emergencyPreventsTimelyNotice informsAfterEmergencyEnds).violated = .negated ↔
      emergencyPreventsTimelyNotice = .negated ∨ informsAfterEmergencyEnds = .established := by
  cases emergencyPreventsTimelyNotice <;> cases informsAfterEmergencyEnds <;> decide

theorem art18_emergency_violation_undetermined_iff (emergencyPreventsTimelyNotice informsAfterEmergencyEnds : FactStatus) :
    (art18Emergency.expected emergencyPreventsTimelyNotice informsAfterEmergencyEnds).violated = .undetermined ↔
      emergencyPreventsTimelyNotice ≠ .negated ∧ informsAfterEmergencyEnds ≠ .established ∧
        (emergencyPreventsTimelyNotice = .undetermined ∨ informsAfterEmergencyEnds = .undetermined) := by
  cases emergencyPreventsTimelyNotice <;> cases informsAfterEmergencyEnds <;> decide

theorem art18_emergency_boundaries :
    (art18Emergency.expected .established .negated).violated = .established ∧
    (art18Emergency.expected .established .established).violated = .negated ∧
    (art18Emergency.expected .negated .negated).violated = .negated ∧
    (art18Emergency.expected .established .negated).dutyApplies = .established := by
  decide

theorem art18_emergency_unknown_boundaries :
    (art18Emergency.expected .established .undetermined).violated = .undetermined ∧
    (art18Emergency.expected .undetermined .negated).violated = .undetermined ∧
    (art18Emergency.expected .undetermined .established).violated = .negated ∧
    (art18Emergency.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第19条：个人信息保存期限为必要最短时间的义务与违反。 -/
@[legal_model] structure Art19RetentionOutcome where
  /-- 保存期限为必要最短时间的义务成立。 -/
  dutyApplies : FactStatus
  /-- 保存期限超过实现处理目的所必要的最短时间且无法律、行政法规另行规定。 -/
  violated : FactStatus

@[legal_model] def art19Retention :
    LegalModel (FactStatus → FactStatus → Art19RetentionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 19, "1"⟩,
       "除法律、行政法规另有规定外，个人信息的保存期限应当为实现处理目的所必要的最短时间。"⟩
     methods := [.literal]
     conclusion := "保存个人信息（`retainsPersonalInfo`）时，除法律、行政法规另有规定外，保存期限为实现处理目的所必要的最短时间的义务（`dutyApplies`）成立；义务成立而保存期限并非实现处理目的所必要的最短时间且无法律、行政法规另行规定（`retentionShortestNecessaryOrLawOtherwise` 明确否定）时违反（`violated`）成立；义务成立而保存期限是否符合要求未定时未定。"
     scopeNote := "只核第19条个人信息保存期限为必要最短时间的义务。是否保存个人信息、保存期限是否为实现处理目的所必要的最短时间或者法律、行政法规是否另有规定作为外部事实提供；处理目的是否必要、处理时间是否合理不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "保存个人信息",
       "保存期限为实现处理目的所必要的最短时间，或者法律、行政法规另有规定"
     ] },
   fun retainsPersonalInfo retentionShortestNecessaryOrLawOtherwise =>
     { dutyApplies := retainsPersonalInfo
       violated := retainsPersonalInfo.and retentionShortestNecessaryOrLawOtherwise.not }⟩

theorem art19_duty_iff (retainsPersonalInfo retentionShortestNecessaryOrLawOtherwise : FactStatus) :
    (art19Retention.expected retainsPersonalInfo retentionShortestNecessaryOrLawOtherwise).dutyApplies = .established ↔
      retainsPersonalInfo = .established := by
  cases retainsPersonalInfo <;> cases retentionShortestNecessaryOrLawOtherwise <;> decide

theorem art19_duty_negated_iff (retainsPersonalInfo retentionShortestNecessaryOrLawOtherwise : FactStatus) :
    (art19Retention.expected retainsPersonalInfo retentionShortestNecessaryOrLawOtherwise).dutyApplies = .negated ↔
      retainsPersonalInfo = .negated := by
  cases retainsPersonalInfo <;> cases retentionShortestNecessaryOrLawOtherwise <;> decide

theorem art19_duty_undetermined_iff (retainsPersonalInfo retentionShortestNecessaryOrLawOtherwise : FactStatus) :
    (art19Retention.expected retainsPersonalInfo retentionShortestNecessaryOrLawOtherwise).dutyApplies = .undetermined ↔
      retainsPersonalInfo = .undetermined := by
  cases retainsPersonalInfo <;> cases retentionShortestNecessaryOrLawOtherwise <;> decide

theorem art19_violation_iff (retainsPersonalInfo retentionShortestNecessaryOrLawOtherwise : FactStatus) :
    (art19Retention.expected retainsPersonalInfo retentionShortestNecessaryOrLawOtherwise).violated = .established ↔
      retainsPersonalInfo = .established ∧ retentionShortestNecessaryOrLawOtherwise = .negated := by
  cases retainsPersonalInfo <;> cases retentionShortestNecessaryOrLawOtherwise <;> decide

theorem art19_violation_negated_iff (retainsPersonalInfo retentionShortestNecessaryOrLawOtherwise : FactStatus) :
    (art19Retention.expected retainsPersonalInfo retentionShortestNecessaryOrLawOtherwise).violated = .negated ↔
      retainsPersonalInfo = .negated ∨ retentionShortestNecessaryOrLawOtherwise = .established := by
  cases retainsPersonalInfo <;> cases retentionShortestNecessaryOrLawOtherwise <;> decide

theorem art19_violation_undetermined_iff (retainsPersonalInfo retentionShortestNecessaryOrLawOtherwise : FactStatus) :
    (art19Retention.expected retainsPersonalInfo retentionShortestNecessaryOrLawOtherwise).violated = .undetermined ↔
      retainsPersonalInfo ≠ .negated ∧ retentionShortestNecessaryOrLawOtherwise ≠ .established ∧
        (retainsPersonalInfo = .undetermined ∨ retentionShortestNecessaryOrLawOtherwise = .undetermined) := by
  cases retainsPersonalInfo <;> cases retentionShortestNecessaryOrLawOtherwise <;> decide

theorem art19_boundaries :
    (art19Retention.expected .established .negated).violated = .established ∧
    (art19Retention.expected .established .established).violated = .negated ∧
    (art19Retention.expected .negated .negated).violated = .negated ∧
    (art19Retention.expected .established .negated).dutyApplies = .established := by
  decide

theorem art19_unknown_boundaries :
    (art19Retention.expected .established .undetermined).violated = .undetermined ∧
    (art19Retention.expected .undetermined .negated).violated = .undetermined ∧
    (art19Retention.expected .undetermined .established).violated = .negated ∧
    (art19Retention.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第25条：公开其处理的个人信息的单独同意前提与违反。 -/
@[legal_model] structure Art25PublicDisclosureOutcome where
  /-- 公开其处理的个人信息时的单独同意义务成立。 -/
  dutyApplies : FactStatus
  /-- 公开其处理的个人信息而未取得个人单独同意。 -/
  violated : FactStatus

@[legal_model] def art25PublicDisclosure :
    LegalModel (FactStatus → FactStatus → Art25PublicDisclosureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 25, "1"⟩,
       "个人信息处理者不得公开其处理的个人信息，取得个人单独同意的除外。"⟩
     methods := [.literal]
     conclusion := "公开其处理的个人信息（`disclosesProcessedPersonalInfo`）时，取得个人单独同意的义务（`dutyApplies`）成立；义务成立而未取得个人单独同意（`separateConsentObtained` 明确否定）时违反（`violated`）成立；义务成立而是否取得个人单独同意未定时未定。"
     scopeNote := "只核第25条不得公开其处理的个人信息、取得个人单独同意的除外这一禁止。是否公开其处理的个人信息、是否取得个人单独同意作为外部事实提供；第23条向其他处理者提供、第27条已公开个人信息的处理不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "公开其处理的个人信息",
       "公开前取得个人单独同意"
     ] },
   fun disclosesProcessedPersonalInfo separateConsentObtained =>
     { dutyApplies := disclosesProcessedPersonalInfo
       violated := disclosesProcessedPersonalInfo.and separateConsentObtained.not }⟩

theorem art25_duty_iff (disclosesProcessedPersonalInfo separateConsentObtained : FactStatus) :
    (art25PublicDisclosure.expected disclosesProcessedPersonalInfo separateConsentObtained).dutyApplies = .established ↔
      disclosesProcessedPersonalInfo = .established := by
  cases disclosesProcessedPersonalInfo <;> cases separateConsentObtained <;> decide

theorem art25_duty_negated_iff (disclosesProcessedPersonalInfo separateConsentObtained : FactStatus) :
    (art25PublicDisclosure.expected disclosesProcessedPersonalInfo separateConsentObtained).dutyApplies = .negated ↔
      disclosesProcessedPersonalInfo = .negated := by
  cases disclosesProcessedPersonalInfo <;> cases separateConsentObtained <;> decide

theorem art25_duty_undetermined_iff (disclosesProcessedPersonalInfo separateConsentObtained : FactStatus) :
    (art25PublicDisclosure.expected disclosesProcessedPersonalInfo separateConsentObtained).dutyApplies = .undetermined ↔
      disclosesProcessedPersonalInfo = .undetermined := by
  cases disclosesProcessedPersonalInfo <;> cases separateConsentObtained <;> decide

theorem art25_violation_iff (disclosesProcessedPersonalInfo separateConsentObtained : FactStatus) :
    (art25PublicDisclosure.expected disclosesProcessedPersonalInfo separateConsentObtained).violated = .established ↔
      disclosesProcessedPersonalInfo = .established ∧ separateConsentObtained = .negated := by
  cases disclosesProcessedPersonalInfo <;> cases separateConsentObtained <;> decide

theorem art25_violation_negated_iff (disclosesProcessedPersonalInfo separateConsentObtained : FactStatus) :
    (art25PublicDisclosure.expected disclosesProcessedPersonalInfo separateConsentObtained).violated = .negated ↔
      disclosesProcessedPersonalInfo = .negated ∨ separateConsentObtained = .established := by
  cases disclosesProcessedPersonalInfo <;> cases separateConsentObtained <;> decide

theorem art25_violation_undetermined_iff (disclosesProcessedPersonalInfo separateConsentObtained : FactStatus) :
    (art25PublicDisclosure.expected disclosesProcessedPersonalInfo separateConsentObtained).violated = .undetermined ↔
      disclosesProcessedPersonalInfo ≠ .negated ∧ separateConsentObtained ≠ .established ∧
        (disclosesProcessedPersonalInfo = .undetermined ∨ separateConsentObtained = .undetermined) := by
  cases disclosesProcessedPersonalInfo <;> cases separateConsentObtained <;> decide

theorem art25_boundaries :
    (art25PublicDisclosure.expected .established .negated).violated = .established ∧
    (art25PublicDisclosure.expected .established .established).violated = .negated ∧
    (art25PublicDisclosure.expected .negated .negated).violated = .negated ∧
    (art25PublicDisclosure.expected .established .negated).dutyApplies = .established := by
  decide

theorem art25_unknown_boundaries :
    (art25PublicDisclosure.expected .established .undetermined).violated = .undetermined ∧
    (art25PublicDisclosure.expected .undetermined .negated).violated = .undetermined ∧
    (art25PublicDisclosure.expected .undetermined .established).violated = .negated ∧
    (art25PublicDisclosure.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第26条：公共场所安装图像采集、个人身份识别设备的要求与违反。 -/
@[legal_model] structure Art26InstallationOutcome where
  /-- 公共场所安装图像采集、个人身份识别设备的要求成立。 -/
  dutyApplies : FactStatus
  /-- 公共场所安装设备不满足公共安全所必需、遵守规定并设置显著提示标识的要求。 -/
  violated : FactStatus

@[legal_model] def art26Installation :
    LegalModel (FactStatus → FactStatus → Art26InstallationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 26, "1"⟩,
       "在公共场所安装图像采集、个人身份识别设备，应当为维护公共安全所必需，遵守国家有关规定，并设置显著的提示标识。所收集的个人图像、身份识别信息只能用于维护公共安全的目的，不得用于其他目的；取得个人单独同意的除外。"⟩
     methods := [.literal]
     conclusion := "在公共场所安装图像采集、个人身份识别设备（`installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace`）时，为维护公共安全所必需、遵守国家有关规定并设置显著提示标识的义务（`dutyApplies`）成立；义务成立而未满足上述要求（`installationNecessaryCompliantAndMarked` 明确否定）时违反（`violated`）成立；义务成立而是否符合要求未定时未定。"
     scopeNote := "只核第26条在公共场所安装图像采集、个人身份识别设备的要求。是否在公共场所安装、是否为维护公共安全所必需、是否遵守国家有关规定、是否设置显著提示标识作为外部事实提供；第26条所收集信息的用途限制不在本模型展开；第51条安全保护措施、法律责任条款不在本模型展开。"
     externalFacts := [
       "在公共场所安装图像采集、个人身份识别设备",
       "安装为维护公共安全所必需，遵守国家有关规定，并设置显著的提示标识"
     ] },
   fun installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace installationNecessaryCompliantAndMarked =>
     { dutyApplies := installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace
       violated := installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace.and installationNecessaryCompliantAndMarked.not }⟩

theorem art26_install_duty_iff (installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace installationNecessaryCompliantAndMarked : FactStatus) :
    (art26Installation.expected installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace installationNecessaryCompliantAndMarked).dutyApplies = .established ↔
      installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace = .established := by
  cases installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace <;> cases installationNecessaryCompliantAndMarked <;> decide

theorem art26_install_duty_negated_iff (installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace installationNecessaryCompliantAndMarked : FactStatus) :
    (art26Installation.expected installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace installationNecessaryCompliantAndMarked).dutyApplies = .negated ↔
      installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace = .negated := by
  cases installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace <;> cases installationNecessaryCompliantAndMarked <;> decide

theorem art26_install_duty_undetermined_iff (installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace installationNecessaryCompliantAndMarked : FactStatus) :
    (art26Installation.expected installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace installationNecessaryCompliantAndMarked).dutyApplies = .undetermined ↔
      installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace = .undetermined := by
  cases installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace <;> cases installationNecessaryCompliantAndMarked <;> decide

theorem art26_install_violation_iff (installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace installationNecessaryCompliantAndMarked : FactStatus) :
    (art26Installation.expected installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace installationNecessaryCompliantAndMarked).violated = .established ↔
      installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace = .established ∧ installationNecessaryCompliantAndMarked = .negated := by
  cases installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace <;> cases installationNecessaryCompliantAndMarked <;> decide

theorem art26_install_violation_negated_iff (installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace installationNecessaryCompliantAndMarked : FactStatus) :
    (art26Installation.expected installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace installationNecessaryCompliantAndMarked).violated = .negated ↔
      installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace = .negated ∨ installationNecessaryCompliantAndMarked = .established := by
  cases installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace <;> cases installationNecessaryCompliantAndMarked <;> decide

theorem art26_install_violation_undetermined_iff (installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace installationNecessaryCompliantAndMarked : FactStatus) :
    (art26Installation.expected installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace installationNecessaryCompliantAndMarked).violated = .undetermined ↔
      installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace ≠ .negated ∧ installationNecessaryCompliantAndMarked ≠ .established ∧
        (installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace = .undetermined ∨ installationNecessaryCompliantAndMarked = .undetermined) := by
  cases installsImageCollectionOrIdentityRecognitionDeviceInPublicPlace <;> cases installationNecessaryCompliantAndMarked <;> decide

theorem art26_install_boundaries :
    (art26Installation.expected .established .negated).violated = .established ∧
    (art26Installation.expected .established .established).violated = .negated ∧
    (art26Installation.expected .negated .negated).violated = .negated ∧
    (art26Installation.expected .established .negated).dutyApplies = .established := by
  decide

theorem art26_install_unknown_boundaries :
    (art26Installation.expected .established .undetermined).violated = .undetermined ∧
    (art26Installation.expected .undetermined .negated).violated = .undetermined ∧
    (art26Installation.expected .undetermined .established).violated = .negated ∧
    (art26Installation.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第26条：所收集个人图像、身份识别信息用于其他目的的单独同意前提与违反。 -/
@[legal_model] structure Art26UseOutcome where
  /-- 将所收集信息用于其他目的时的单独同意义务成立。 -/
  dutyApplies : FactStatus
  /-- 将所收集信息用于维护公共安全以外的目的而未取得个人单独同意。 -/
  violated : FactStatus

@[legal_model] def art26Use :
    LegalModel (FactStatus → FactStatus → Art26UseOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 26, "1"⟩,
       "在公共场所安装图像采集、个人身份识别设备，应当为维护公共安全所必需，遵守国家有关规定，并设置显著的提示标识。所收集的个人图像、身份识别信息只能用于维护公共安全的目的，不得用于其他目的；取得个人单独同意的除外。"⟩
     methods := [.literal]
     conclusion := "将所收集的个人图像、身份识别信息用于维护公共安全以外的目的（`usesCollectedInfoForOtherPurposes`）时，取得个人单独同意的义务（`dutyApplies`）成立；义务成立而未取得个人单独同意（`separateConsentObtained` 明确否定）时违反（`violated`）成立；义务成立而是否取得个人单独同意未定时未定。"
     scopeNote := "只核第26条所收集个人图像、身份识别信息只能用于维护公共安全目的、取得个人单独同意的除外这一用途限制。是否将所收集信息用于其他目的、是否取得个人单独同意作为外部事实提供；第26条安装设备的要求不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "将所收集的个人图像、身份识别信息用于维护公共安全以外的目的",
       "取得个人单独同意"
     ] },
   fun usesCollectedInfoForOtherPurposes separateConsentObtained =>
     { dutyApplies := usesCollectedInfoForOtherPurposes
       violated := usesCollectedInfoForOtherPurposes.and separateConsentObtained.not }⟩

theorem art26_use_duty_iff (usesCollectedInfoForOtherPurposes separateConsentObtained : FactStatus) :
    (art26Use.expected usesCollectedInfoForOtherPurposes separateConsentObtained).dutyApplies = .established ↔
      usesCollectedInfoForOtherPurposes = .established := by
  cases usesCollectedInfoForOtherPurposes <;> cases separateConsentObtained <;> decide

theorem art26_use_duty_negated_iff (usesCollectedInfoForOtherPurposes separateConsentObtained : FactStatus) :
    (art26Use.expected usesCollectedInfoForOtherPurposes separateConsentObtained).dutyApplies = .negated ↔
      usesCollectedInfoForOtherPurposes = .negated := by
  cases usesCollectedInfoForOtherPurposes <;> cases separateConsentObtained <;> decide

theorem art26_use_duty_undetermined_iff (usesCollectedInfoForOtherPurposes separateConsentObtained : FactStatus) :
    (art26Use.expected usesCollectedInfoForOtherPurposes separateConsentObtained).dutyApplies = .undetermined ↔
      usesCollectedInfoForOtherPurposes = .undetermined := by
  cases usesCollectedInfoForOtherPurposes <;> cases separateConsentObtained <;> decide

theorem art26_use_violation_iff (usesCollectedInfoForOtherPurposes separateConsentObtained : FactStatus) :
    (art26Use.expected usesCollectedInfoForOtherPurposes separateConsentObtained).violated = .established ↔
      usesCollectedInfoForOtherPurposes = .established ∧ separateConsentObtained = .negated := by
  cases usesCollectedInfoForOtherPurposes <;> cases separateConsentObtained <;> decide

theorem art26_use_violation_negated_iff (usesCollectedInfoForOtherPurposes separateConsentObtained : FactStatus) :
    (art26Use.expected usesCollectedInfoForOtherPurposes separateConsentObtained).violated = .negated ↔
      usesCollectedInfoForOtherPurposes = .negated ∨ separateConsentObtained = .established := by
  cases usesCollectedInfoForOtherPurposes <;> cases separateConsentObtained <;> decide

theorem art26_use_violation_undetermined_iff (usesCollectedInfoForOtherPurposes separateConsentObtained : FactStatus) :
    (art26Use.expected usesCollectedInfoForOtherPurposes separateConsentObtained).violated = .undetermined ↔
      usesCollectedInfoForOtherPurposes ≠ .negated ∧ separateConsentObtained ≠ .established ∧
        (usesCollectedInfoForOtherPurposes = .undetermined ∨ separateConsentObtained = .undetermined) := by
  cases usesCollectedInfoForOtherPurposes <;> cases separateConsentObtained <;> decide

theorem art26_use_boundaries :
    (art26Use.expected .established .negated).violated = .established ∧
    (art26Use.expected .established .established).violated = .negated ∧
    (art26Use.expected .negated .negated).violated = .negated ∧
    (art26Use.expected .established .negated).dutyApplies = .established := by
  decide

theorem art26_use_unknown_boundaries :
    (art26Use.expected .established .undetermined).violated = .undetermined ∧
    (art26Use.expected .undetermined .negated).violated = .undetermined ∧
    (art26Use.expected .undetermined .established).violated = .negated ∧
    (art26Use.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第27条：在合理范围内处理已合法公开个人信息的边界与违反。 -/
@[legal_model] structure Art27PublicInfoOutcome where
  /-- 处理已合法公开个人信息时的合理范围边界成立。 -/
  dutyApplies : FactStatus
  /-- 处理已合法公开的个人信息超出合理范围或者个人已明确拒绝。 -/
  violated : FactStatus

@[legal_model] def art27PublicInfo :
    LegalModel (FactStatus → FactStatus → Art27PublicInfoOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 27, "1"⟩,
       "个人信息处理者可以在合理的范围内处理个人自行公开或者其他已经合法公开的个人信息；个人明确拒绝的除外。个人信息处理者处理已公开的个人信息，对个人权益有重大影响的，应当依照本法规定取得个人同意。"⟩
     methods := [.literal]
     conclusion := "处理个人自行公开或者其他已经合法公开的个人信息（`processesVoluntarilyOrLawfullyDisclosedPersonalInfo`）时，在合理范围内处理且个人未明确拒绝的义务（`dutyApplies`）成立；义务成立而超出合理范围或者个人明确拒绝（`withinReasonableScopeAndNoExplicitRefusal` 明确否定）时违反（`violated`）成立；义务成立而是否在合理范围内、个人是否明确拒绝未定时未定。"
     scopeNote := "只核第27条处理个人自行公开或者其他已经合法公开的个人信息的合理范围边界。初始公开是否合法、处理是否在合理范围内、个人是否明确拒绝作为外部事实提供；第27条对个人权益有重大影响时取得个人同意不在本模型展开；第25条公开其处理的个人信息不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "处理个人自行公开或者其他已经合法公开的个人信息",
       "在合理范围内处理，且个人未明确拒绝"
     ] },
   fun processesVoluntarilyOrLawfullyDisclosedPersonalInfo withinReasonableScopeAndNoExplicitRefusal =>
     { dutyApplies := processesVoluntarilyOrLawfullyDisclosedPersonalInfo
       violated := processesVoluntarilyOrLawfullyDisclosedPersonalInfo.and withinReasonableScopeAndNoExplicitRefusal.not }⟩

theorem art27_duty_iff (processesVoluntarilyOrLawfullyDisclosedPersonalInfo withinReasonableScopeAndNoExplicitRefusal : FactStatus) :
    (art27PublicInfo.expected processesVoluntarilyOrLawfullyDisclosedPersonalInfo withinReasonableScopeAndNoExplicitRefusal).dutyApplies = .established ↔
      processesVoluntarilyOrLawfullyDisclosedPersonalInfo = .established := by
  cases processesVoluntarilyOrLawfullyDisclosedPersonalInfo <;> cases withinReasonableScopeAndNoExplicitRefusal <;> decide

theorem art27_duty_negated_iff (processesVoluntarilyOrLawfullyDisclosedPersonalInfo withinReasonableScopeAndNoExplicitRefusal : FactStatus) :
    (art27PublicInfo.expected processesVoluntarilyOrLawfullyDisclosedPersonalInfo withinReasonableScopeAndNoExplicitRefusal).dutyApplies = .negated ↔
      processesVoluntarilyOrLawfullyDisclosedPersonalInfo = .negated := by
  cases processesVoluntarilyOrLawfullyDisclosedPersonalInfo <;> cases withinReasonableScopeAndNoExplicitRefusal <;> decide

theorem art27_duty_undetermined_iff (processesVoluntarilyOrLawfullyDisclosedPersonalInfo withinReasonableScopeAndNoExplicitRefusal : FactStatus) :
    (art27PublicInfo.expected processesVoluntarilyOrLawfullyDisclosedPersonalInfo withinReasonableScopeAndNoExplicitRefusal).dutyApplies = .undetermined ↔
      processesVoluntarilyOrLawfullyDisclosedPersonalInfo = .undetermined := by
  cases processesVoluntarilyOrLawfullyDisclosedPersonalInfo <;> cases withinReasonableScopeAndNoExplicitRefusal <;> decide

theorem art27_violation_iff (processesVoluntarilyOrLawfullyDisclosedPersonalInfo withinReasonableScopeAndNoExplicitRefusal : FactStatus) :
    (art27PublicInfo.expected processesVoluntarilyOrLawfullyDisclosedPersonalInfo withinReasonableScopeAndNoExplicitRefusal).violated = .established ↔
      processesVoluntarilyOrLawfullyDisclosedPersonalInfo = .established ∧ withinReasonableScopeAndNoExplicitRefusal = .negated := by
  cases processesVoluntarilyOrLawfullyDisclosedPersonalInfo <;> cases withinReasonableScopeAndNoExplicitRefusal <;> decide

theorem art27_violation_negated_iff (processesVoluntarilyOrLawfullyDisclosedPersonalInfo withinReasonableScopeAndNoExplicitRefusal : FactStatus) :
    (art27PublicInfo.expected processesVoluntarilyOrLawfullyDisclosedPersonalInfo withinReasonableScopeAndNoExplicitRefusal).violated = .negated ↔
      processesVoluntarilyOrLawfullyDisclosedPersonalInfo = .negated ∨ withinReasonableScopeAndNoExplicitRefusal = .established := by
  cases processesVoluntarilyOrLawfullyDisclosedPersonalInfo <;> cases withinReasonableScopeAndNoExplicitRefusal <;> decide

theorem art27_violation_undetermined_iff (processesVoluntarilyOrLawfullyDisclosedPersonalInfo withinReasonableScopeAndNoExplicitRefusal : FactStatus) :
    (art27PublicInfo.expected processesVoluntarilyOrLawfullyDisclosedPersonalInfo withinReasonableScopeAndNoExplicitRefusal).violated = .undetermined ↔
      processesVoluntarilyOrLawfullyDisclosedPersonalInfo ≠ .negated ∧ withinReasonableScopeAndNoExplicitRefusal ≠ .established ∧
        (processesVoluntarilyOrLawfullyDisclosedPersonalInfo = .undetermined ∨ withinReasonableScopeAndNoExplicitRefusal = .undetermined) := by
  cases processesVoluntarilyOrLawfullyDisclosedPersonalInfo <;> cases withinReasonableScopeAndNoExplicitRefusal <;> decide

theorem art27_boundaries :
    (art27PublicInfo.expected .established .negated).violated = .established ∧
    (art27PublicInfo.expected .established .established).violated = .negated ∧
    (art27PublicInfo.expected .negated .negated).violated = .negated ∧
    (art27PublicInfo.expected .established .negated).dutyApplies = .established := by
  decide

theorem art27_unknown_boundaries :
    (art27PublicInfo.expected .established .undetermined).violated = .undetermined ∧
    (art27PublicInfo.expected .undetermined .negated).violated = .undetermined ∧
    (art27PublicInfo.expected .undetermined .established).violated = .negated ∧
    (art27PublicInfo.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第27条：处理已公开个人信息对个人权益有重大影响时取得同意的义务与违反。 -/
@[legal_model] structure Art27SignificantImpactOutcome where
  /-- 对个人权益有重大影响时取得个人同意的义务成立。 -/
  dutyApplies : FactStatus
  /-- 处理已公开个人信息对个人权益有重大影响而未依照本法规定取得个人同意。 -/
  violated : FactStatus

@[legal_model] def art27SignificantImpact :
    LegalModel (FactStatus → FactStatus → Art27SignificantImpactOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_064", "2021-11-01", 27, "1"⟩,
       "个人信息处理者可以在合理的范围内处理个人自行公开或者其他已经合法公开的个人信息；个人明确拒绝的除外。个人信息处理者处理已公开的个人信息，对个人权益有重大影响的，应当依照本法规定取得个人同意。"⟩
     methods := [.literal]
     conclusion := "处理已公开的个人信息对个人权益有重大影响（`processingDisclosedInfoSignificantlyAffectsRights`）时，依照本法规定取得个人同意的义务（`dutyApplies`）成立；义务成立而未依照本法规定取得个人同意（`consentObtainedPerLaw` 明确否定）时违反（`violated`）成立；义务成立而是否取得个人同意未定时未定。"
     scopeNote := "只核第27条处理已公开个人信息对个人权益有重大影响时取得个人同意的义务。处理是否对个人权益有重大影响、是否依照本法规定取得个人同意作为外部事实提供；第27条合理范围处理规则与第25条公开其处理的个人信息不在本模型展开；本条规定须依照本法其他规定取得同意，同意的具体要件不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "处理已公开的个人信息，对个人权益有重大影响",
       "依照本法规定取得个人同意"
     ] },
   fun processingDisclosedInfoSignificantlyAffectsRights consentObtainedPerLaw =>
     { dutyApplies := processingDisclosedInfoSignificantlyAffectsRights
       violated := processingDisclosedInfoSignificantlyAffectsRights.and consentObtainedPerLaw.not }⟩

theorem art27_impact_duty_iff (processingDisclosedInfoSignificantlyAffectsRights consentObtainedPerLaw : FactStatus) :
    (art27SignificantImpact.expected processingDisclosedInfoSignificantlyAffectsRights consentObtainedPerLaw).dutyApplies = .established ↔
      processingDisclosedInfoSignificantlyAffectsRights = .established := by
  cases processingDisclosedInfoSignificantlyAffectsRights <;> cases consentObtainedPerLaw <;> decide

theorem art27_impact_duty_negated_iff (processingDisclosedInfoSignificantlyAffectsRights consentObtainedPerLaw : FactStatus) :
    (art27SignificantImpact.expected processingDisclosedInfoSignificantlyAffectsRights consentObtainedPerLaw).dutyApplies = .negated ↔
      processingDisclosedInfoSignificantlyAffectsRights = .negated := by
  cases processingDisclosedInfoSignificantlyAffectsRights <;> cases consentObtainedPerLaw <;> decide

theorem art27_impact_duty_undetermined_iff (processingDisclosedInfoSignificantlyAffectsRights consentObtainedPerLaw : FactStatus) :
    (art27SignificantImpact.expected processingDisclosedInfoSignificantlyAffectsRights consentObtainedPerLaw).dutyApplies = .undetermined ↔
      processingDisclosedInfoSignificantlyAffectsRights = .undetermined := by
  cases processingDisclosedInfoSignificantlyAffectsRights <;> cases consentObtainedPerLaw <;> decide

theorem art27_impact_violation_iff (processingDisclosedInfoSignificantlyAffectsRights consentObtainedPerLaw : FactStatus) :
    (art27SignificantImpact.expected processingDisclosedInfoSignificantlyAffectsRights consentObtainedPerLaw).violated = .established ↔
      processingDisclosedInfoSignificantlyAffectsRights = .established ∧ consentObtainedPerLaw = .negated := by
  cases processingDisclosedInfoSignificantlyAffectsRights <;> cases consentObtainedPerLaw <;> decide

theorem art27_impact_violation_negated_iff (processingDisclosedInfoSignificantlyAffectsRights consentObtainedPerLaw : FactStatus) :
    (art27SignificantImpact.expected processingDisclosedInfoSignificantlyAffectsRights consentObtainedPerLaw).violated = .negated ↔
      processingDisclosedInfoSignificantlyAffectsRights = .negated ∨ consentObtainedPerLaw = .established := by
  cases processingDisclosedInfoSignificantlyAffectsRights <;> cases consentObtainedPerLaw <;> decide

theorem art27_impact_violation_undetermined_iff (processingDisclosedInfoSignificantlyAffectsRights consentObtainedPerLaw : FactStatus) :
    (art27SignificantImpact.expected processingDisclosedInfoSignificantlyAffectsRights consentObtainedPerLaw).violated = .undetermined ↔
      processingDisclosedInfoSignificantlyAffectsRights ≠ .negated ∧ consentObtainedPerLaw ≠ .established ∧
        (processingDisclosedInfoSignificantlyAffectsRights = .undetermined ∨ consentObtainedPerLaw = .undetermined) := by
  cases processingDisclosedInfoSignificantlyAffectsRights <;> cases consentObtainedPerLaw <;> decide

theorem art27_impact_boundaries :
    (art27SignificantImpact.expected .established .negated).violated = .established ∧
    (art27SignificantImpact.expected .established .established).violated = .negated ∧
    (art27SignificantImpact.expected .negated .negated).violated = .negated ∧
    (art27SignificantImpact.expected .established .negated).dutyApplies = .established := by
  decide

theorem art27_impact_unknown_boundaries :
    (art27SignificantImpact.expected .established .undetermined).violated = .undetermined ∧
    (art27SignificantImpact.expected .undetermined .negated).violated = .undetermined ∧
    (art27SignificantImpact.expected .undetermined .established).violated = .negated ∧
    (art27SignificantImpact.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

end CnLaw.Semantics.PersonalInformation.ProcessingRules
