import CnLaw.Kernel.LegalModel.Attributes

/-!
# 网络安全法：网络信息安全（用户信息保护与违法信息处置）

《中华人民共和国网络安全法》（`cn_05_048`，2025 年修正，2026-01-01 施行）第42条、第43条、第44条、
第45条、第46条、第47条、第48条、第49条、第50条、第51条、第52条的语义模型。
每个模型只覆盖条文的一个义务、禁止或边界结构，三态取值采用强 Kleene 逻辑，具体边界由定理逐格锁定。
-/

namespace CnLaw.Semantics.Cybersecurity.InformationSecurity

open CnLaw CnLaw.Organization


/-- 第42条第1款：对收集的用户信息严格保密并建立健全用户信息保护制度的义务与违反。 -/
@[legal_model] structure Art42ConfidentialityOutcome where
  /-- 对收集的用户信息严格保密并建立健全用户信息保护制度的义务成立。 -/
  dutyApplies : FactStatus
  /-- 未对收集的用户信息严格保密或者未建立健全用户信息保护制度。 -/
  violated : FactStatus

@[legal_model] def art42Confidentiality :
    LegalModel (FactStatus → FactStatus → Art42ConfidentialityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_048", "2026-01-01", 42, "1"⟩,
       "网络运营者应当对其收集的用户信息严格保密，并建立健全用户信息保护制度。"⟩
     methods := [.literal]
     conclusion := "收集用户信息（`collectsUserInfo`）时，对收集的用户信息严格保密并建立健全用户信息保护制度的义务（`dutyApplies`）成立；义务成立而未严格保密或者未建立健全用户信息保护制度（`keepsConfidentialAndEstablishesProtectionSystem` 明确否定）时违反（`violated`）成立；义务成立而是否严格保密、是否建立健全制度未定时未定。"
     scopeNote := "只核第42条第1款网络运营者对收集的用户信息严格保密并建立健全用户信息保护制度的义务。是否收集用户信息、是否严格保密并建立健全用户信息保护制度作为外部事实提供；第42条第2款关于处理个人信息遵守民法典、个人信息保护法等法律的准用规定不在本模型展开；账号注销等具体规则不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "网络运营者收集用户信息",
       "对收集的用户信息严格保密，并建立健全用户信息保护制度"
     ] },
   fun collectsUserInfo keepsConfidentialAndEstablishesProtectionSystem =>
     { dutyApplies := collectsUserInfo
       violated := collectsUserInfo.and keepsConfidentialAndEstablishesProtectionSystem.not }⟩

theorem art42_duty_iff (collectsUserInfo keepsConfidentialAndEstablishesProtectionSystem : FactStatus) :
    (art42Confidentiality.expected collectsUserInfo keepsConfidentialAndEstablishesProtectionSystem).dutyApplies = .established ↔
      collectsUserInfo = .established := by
  cases collectsUserInfo <;> cases keepsConfidentialAndEstablishesProtectionSystem <;> decide

theorem art42_duty_negated_iff (collectsUserInfo keepsConfidentialAndEstablishesProtectionSystem : FactStatus) :
    (art42Confidentiality.expected collectsUserInfo keepsConfidentialAndEstablishesProtectionSystem).dutyApplies = .negated ↔
      collectsUserInfo = .negated := by
  cases collectsUserInfo <;> cases keepsConfidentialAndEstablishesProtectionSystem <;> decide

theorem art42_duty_undetermined_iff (collectsUserInfo keepsConfidentialAndEstablishesProtectionSystem : FactStatus) :
    (art42Confidentiality.expected collectsUserInfo keepsConfidentialAndEstablishesProtectionSystem).dutyApplies = .undetermined ↔
      collectsUserInfo = .undetermined := by
  cases collectsUserInfo <;> cases keepsConfidentialAndEstablishesProtectionSystem <;> decide

theorem art42_violation_iff (collectsUserInfo keepsConfidentialAndEstablishesProtectionSystem : FactStatus) :
    (art42Confidentiality.expected collectsUserInfo keepsConfidentialAndEstablishesProtectionSystem).violated = .established ↔
      collectsUserInfo = .established ∧ keepsConfidentialAndEstablishesProtectionSystem = .negated := by
  cases collectsUserInfo <;> cases keepsConfidentialAndEstablishesProtectionSystem <;> decide

theorem art42_violation_negated_iff (collectsUserInfo keepsConfidentialAndEstablishesProtectionSystem : FactStatus) :
    (art42Confidentiality.expected collectsUserInfo keepsConfidentialAndEstablishesProtectionSystem).violated = .negated ↔
      collectsUserInfo = .negated ∨ keepsConfidentialAndEstablishesProtectionSystem = .established := by
  cases collectsUserInfo <;> cases keepsConfidentialAndEstablishesProtectionSystem <;> decide

theorem art42_violation_undetermined_iff (collectsUserInfo keepsConfidentialAndEstablishesProtectionSystem : FactStatus) :
    (art42Confidentiality.expected collectsUserInfo keepsConfidentialAndEstablishesProtectionSystem).violated = .undetermined ↔
      collectsUserInfo ≠ .negated ∧ keepsConfidentialAndEstablishesProtectionSystem ≠ .established ∧
        (collectsUserInfo = .undetermined ∨ keepsConfidentialAndEstablishesProtectionSystem = .undetermined) := by
  cases collectsUserInfo <;> cases keepsConfidentialAndEstablishesProtectionSystem <;> decide

theorem art42_boundaries :
    (art42Confidentiality.expected .established .negated).violated = .established ∧
    (art42Confidentiality.expected .established .established).violated = .negated ∧
    (art42Confidentiality.expected .negated .negated).violated = .negated ∧
    (art42Confidentiality.expected .established .negated).dutyApplies = .established := by
  decide

theorem art42_unknown_boundaries :
    (art42Confidentiality.expected .established .undetermined).violated = .undetermined ∧
    (art42Confidentiality.expected .undetermined .negated).violated = .undetermined ∧
    (art42Confidentiality.expected .undetermined .established).violated = .negated ∧
    (art42Confidentiality.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第43条第1款：收集、使用个人信息遵循合法、正当、必要原则并公开规则、明示范围、取得同意义务与违反。 -/
@[legal_model] structure Art43PrinciplesOutcome where
  /-- 收集、使用个人信息的合法、正当、必要及公开、明示、同定义务成立。 -/
  dutyApplies : FactStatus
  /-- 收集、使用个人信息未遵循合法、正当、必要原则或者未公开规则、明示范围和取得同意。 -/
  violated : FactStatus

@[legal_model] def art43Principles :
    LegalModel (FactStatus → FactStatus → Art43PrinciplesOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_048", "2026-01-01", 43, "1"⟩,
       "网络运营者收集、使用个人信息，应当遵循合法、正当、必要的原则，公开收集、使用规则，明示收集、使用信息的目的、方式和范围，并经被收集者同意。"⟩
     methods := [.literal]
     conclusion := "收集、使用个人信息（`collectsOrUsesPersonalInfo`）时，遵循合法、正当、必要原则，公开收集、使用规则，明示收集、使用信息的目的、方式和范围，并经被收集者同意的义务（`dutyApplies`）成立；义务成立而未满足上述要求（`meetsLawfulProperNecessaryAndConsentRequirements` 明确否定）时违反（`violated`）成立；义务成立而是否符合要求未定时未定。"
     scopeNote := "只核第43条第1款收集、使用个人信息的合法、正当、必要原则以及公开规则、明示目的方式和范围、取得同意的义务。是否收集、使用个人信息，是否遵循合法、正当、必要原则、公开收集使用规则、明示目的方式和范围并经被收集者同意作为外部事实提供；第43条第2款无关信息与约定边界不在本模型展开；第41条、第42条和第44条以下的其他规则不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "网络运营者收集、使用个人信息",
       "收集、使用遵循合法、正当、必要的原则，公开收集、使用规则，明示收集、使用信息的目的、方式和范围，并经被收集者同意"
     ] },
   fun collectsOrUsesPersonalInfo meetsLawfulProperNecessaryAndConsentRequirements =>
     { dutyApplies := collectsOrUsesPersonalInfo
       violated := collectsOrUsesPersonalInfo.and meetsLawfulProperNecessaryAndConsentRequirements.not }⟩

theorem art43_principles_duty_iff (collectsOrUsesPersonalInfo meetsLawfulProperNecessaryAndConsentRequirements : FactStatus) :
    (art43Principles.expected collectsOrUsesPersonalInfo meetsLawfulProperNecessaryAndConsentRequirements).dutyApplies = .established ↔
      collectsOrUsesPersonalInfo = .established := by
  cases collectsOrUsesPersonalInfo <;> cases meetsLawfulProperNecessaryAndConsentRequirements <;> decide

theorem art43_principles_duty_negated_iff (collectsOrUsesPersonalInfo meetsLawfulProperNecessaryAndConsentRequirements : FactStatus) :
    (art43Principles.expected collectsOrUsesPersonalInfo meetsLawfulProperNecessaryAndConsentRequirements).dutyApplies = .negated ↔
      collectsOrUsesPersonalInfo = .negated := by
  cases collectsOrUsesPersonalInfo <;> cases meetsLawfulProperNecessaryAndConsentRequirements <;> decide

theorem art43_principles_duty_undetermined_iff (collectsOrUsesPersonalInfo meetsLawfulProperNecessaryAndConsentRequirements : FactStatus) :
    (art43Principles.expected collectsOrUsesPersonalInfo meetsLawfulProperNecessaryAndConsentRequirements).dutyApplies = .undetermined ↔
      collectsOrUsesPersonalInfo = .undetermined := by
  cases collectsOrUsesPersonalInfo <;> cases meetsLawfulProperNecessaryAndConsentRequirements <;> decide

theorem art43_principles_violation_iff (collectsOrUsesPersonalInfo meetsLawfulProperNecessaryAndConsentRequirements : FactStatus) :
    (art43Principles.expected collectsOrUsesPersonalInfo meetsLawfulProperNecessaryAndConsentRequirements).violated = .established ↔
      collectsOrUsesPersonalInfo = .established ∧ meetsLawfulProperNecessaryAndConsentRequirements = .negated := by
  cases collectsOrUsesPersonalInfo <;> cases meetsLawfulProperNecessaryAndConsentRequirements <;> decide

theorem art43_principles_violation_negated_iff (collectsOrUsesPersonalInfo meetsLawfulProperNecessaryAndConsentRequirements : FactStatus) :
    (art43Principles.expected collectsOrUsesPersonalInfo meetsLawfulProperNecessaryAndConsentRequirements).violated = .negated ↔
      collectsOrUsesPersonalInfo = .negated ∨ meetsLawfulProperNecessaryAndConsentRequirements = .established := by
  cases collectsOrUsesPersonalInfo <;> cases meetsLawfulProperNecessaryAndConsentRequirements <;> decide

theorem art43_principles_violation_undetermined_iff (collectsOrUsesPersonalInfo meetsLawfulProperNecessaryAndConsentRequirements : FactStatus) :
    (art43Principles.expected collectsOrUsesPersonalInfo meetsLawfulProperNecessaryAndConsentRequirements).violated = .undetermined ↔
      collectsOrUsesPersonalInfo ≠ .negated ∧ meetsLawfulProperNecessaryAndConsentRequirements ≠ .established ∧
        (collectsOrUsesPersonalInfo = .undetermined ∨ meetsLawfulProperNecessaryAndConsentRequirements = .undetermined) := by
  cases collectsOrUsesPersonalInfo <;> cases meetsLawfulProperNecessaryAndConsentRequirements <;> decide

theorem art43_principles_boundaries :
    (art43Principles.expected .established .negated).violated = .established ∧
    (art43Principles.expected .established .established).violated = .negated ∧
    (art43Principles.expected .negated .negated).violated = .negated ∧
    (art43Principles.expected .established .negated).dutyApplies = .established := by
  decide

theorem art43_principles_unknown_boundaries :
    (art43Principles.expected .established .undetermined).violated = .undetermined ∧
    (art43Principles.expected .undetermined .negated).violated = .undetermined ∧
    (art43Principles.expected .undetermined .established).violated = .negated ∧
    (art43Principles.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第43条第2款：不得收集与服务无关的个人信息，不得违反法律、行政法规规定和双方约定收集、使用个人信息。 -/
@[legal_model] def art43CollectionLimit :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_048", "2026-01-01", 43, "2"⟩,
       "网络运营者不得收集与其提供的服务无关的个人信息，不得违反法律、行政法规的规定和双方的约定收集、使用个人信息，并应当依照法律、行政法规的规定和与用户的约定，处理其保存的个人信息。"⟩
     methods := [.literal]
     conclusion := "网络运营者（`networkOperator`）收集与其提供的服务无关的个人信息，或者违反法律、行政法规的规定和双方的约定收集、使用个人信息（`collectsUnrelatedOrViolatesStatutoryOrAgreedLimits`）均确认时，违反第43条第2款禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第43条第2款不得收集与服务无关的个人信息、不得违反法律、行政法规规定和双方约定收集、使用个人信息的禁止。网络运营者资格以及是否收集与服务无关的个人信息、是否违反法律、行政法规规定和双方约定收集、使用个人信息作为外部事实提供；第43条第2款关于依照法律、行政法规和与用户的约定处理其保存的个人信息不在本模型展开；第43条第1款原则与同意不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "网络运营者",
       "收集与其提供的服务无关的个人信息，或者违反法律、行政法规的规定和双方的约定收集、使用个人信息"
     ] },
   fun networkOperator collectsUnrelatedOrViolatesStatutoryOrAgreedLimits =>
     networkOperator.and collectsUnrelatedOrViolatesStatutoryOrAgreedLimits⟩

theorem art43_limit_iff (networkOperator collectsUnrelatedOrViolatesStatutoryOrAgreedLimits : FactStatus) :
    (art43CollectionLimit.expected networkOperator collectsUnrelatedOrViolatesStatutoryOrAgreedLimits) = .established ↔
      networkOperator = .established ∧ collectsUnrelatedOrViolatesStatutoryOrAgreedLimits = .established := by
  cases networkOperator <;> cases collectsUnrelatedOrViolatesStatutoryOrAgreedLimits <;> decide

theorem art43_limit_negated_iff (networkOperator collectsUnrelatedOrViolatesStatutoryOrAgreedLimits : FactStatus) :
    (art43CollectionLimit.expected networkOperator collectsUnrelatedOrViolatesStatutoryOrAgreedLimits) = .negated ↔
      networkOperator = .negated ∨ collectsUnrelatedOrViolatesStatutoryOrAgreedLimits = .negated := by
  cases networkOperator <;> cases collectsUnrelatedOrViolatesStatutoryOrAgreedLimits <;> decide

theorem art43_limit_undetermined_iff (networkOperator collectsUnrelatedOrViolatesStatutoryOrAgreedLimits : FactStatus) :
    (art43CollectionLimit.expected networkOperator collectsUnrelatedOrViolatesStatutoryOrAgreedLimits) = .undetermined ↔
      networkOperator ≠ .negated ∧ collectsUnrelatedOrViolatesStatutoryOrAgreedLimits ≠ .negated ∧ (networkOperator = .undetermined ∨ collectsUnrelatedOrViolatesStatutoryOrAgreedLimits = .undetermined) := by
  cases networkOperator <;> cases collectsUnrelatedOrViolatesStatutoryOrAgreedLimits <;> decide

theorem art43_limit_boundaries :
    art43CollectionLimit.expected .established .established = .established ∧
    art43CollectionLimit.expected .established .negated = .negated ∧
    art43CollectionLimit.expected .negated .established = .negated ∧
    art43CollectionLimit.expected .negated .negated = .negated := by
  decide

theorem art43_limit_unknown_boundaries :
    art43CollectionLimit.expected .established .undetermined = .undetermined ∧
    art43CollectionLimit.expected .undetermined .established = .undetermined ∧
    art43CollectionLimit.expected .negated .undetermined = .negated ∧
    art43CollectionLimit.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第43条第2款：依照法律、行政法规规定和与用户约定处理其保存个人信息的义务与违反。 -/
@[legal_model] structure Art43RetainedHandlingOutcome where
  /-- 依照法律、行政法规和与用户约定处理其保存个人信息的义务成立。 -/
  dutyApplies : FactStatus
  /-- 未依照法律、行政法规规定和与用户的约定处理其保存的个人信息。 -/
  violated : FactStatus

@[legal_model] def art43RetainedHandling :
    LegalModel (FactStatus → FactStatus → Art43RetainedHandlingOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_048", "2026-01-01", 43, "2"⟩,
       "网络运营者不得收集与其提供的服务无关的个人信息，不得违反法律、行政法规的规定和双方的约定收集、使用个人信息，并应当依照法律、行政法规的规定和与用户的约定，处理其保存的个人信息。"⟩
     methods := [.literal]
     conclusion := "保存个人信息（`retainsPersonalInfo`）时，依照法律、行政法规的规定和与用户的约定处理其保存的个人信息的义务（`dutyApplies`）成立；义务成立而未依照法律、行政法规的规定和与用户的约定处理（`handlesRetainedInfoPerLawAndAgreement` 明确否定）时违反（`violated`）成立；义务成立而是否符合法律、行政法规和约定未定时未定。"
     scopeNote := "只核第43条第2款依照法律、行政法规的规定和与用户的约定处理其保存的个人信息的义务。是否保存个人信息、是否依照法律、行政法规规定和与用户的约定处理作为外部事实提供；第43条第1款的原则与同意要求、第43条第2款的禁止性规定不在本模型展开；第45条删除、更正请求权不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "网络运营者保存其收集的个人信息",
       "依照法律、行政法规的规定和与用户的约定处理其保存的个人信息"
     ] },
   fun retainsPersonalInfo handlesRetainedInfoPerLawAndAgreement =>
     { dutyApplies := retainsPersonalInfo
       violated := retainsPersonalInfo.and handlesRetainedInfoPerLawAndAgreement.not }⟩

theorem art43_retained_duty_iff (retainsPersonalInfo handlesRetainedInfoPerLawAndAgreement : FactStatus) :
    (art43RetainedHandling.expected retainsPersonalInfo handlesRetainedInfoPerLawAndAgreement).dutyApplies = .established ↔
      retainsPersonalInfo = .established := by
  cases retainsPersonalInfo <;> cases handlesRetainedInfoPerLawAndAgreement <;> decide

theorem art43_retained_duty_negated_iff (retainsPersonalInfo handlesRetainedInfoPerLawAndAgreement : FactStatus) :
    (art43RetainedHandling.expected retainsPersonalInfo handlesRetainedInfoPerLawAndAgreement).dutyApplies = .negated ↔
      retainsPersonalInfo = .negated := by
  cases retainsPersonalInfo <;> cases handlesRetainedInfoPerLawAndAgreement <;> decide

theorem art43_retained_duty_undetermined_iff (retainsPersonalInfo handlesRetainedInfoPerLawAndAgreement : FactStatus) :
    (art43RetainedHandling.expected retainsPersonalInfo handlesRetainedInfoPerLawAndAgreement).dutyApplies = .undetermined ↔
      retainsPersonalInfo = .undetermined := by
  cases retainsPersonalInfo <;> cases handlesRetainedInfoPerLawAndAgreement <;> decide

theorem art43_retained_violation_iff (retainsPersonalInfo handlesRetainedInfoPerLawAndAgreement : FactStatus) :
    (art43RetainedHandling.expected retainsPersonalInfo handlesRetainedInfoPerLawAndAgreement).violated = .established ↔
      retainsPersonalInfo = .established ∧ handlesRetainedInfoPerLawAndAgreement = .negated := by
  cases retainsPersonalInfo <;> cases handlesRetainedInfoPerLawAndAgreement <;> decide

theorem art43_retained_violation_negated_iff (retainsPersonalInfo handlesRetainedInfoPerLawAndAgreement : FactStatus) :
    (art43RetainedHandling.expected retainsPersonalInfo handlesRetainedInfoPerLawAndAgreement).violated = .negated ↔
      retainsPersonalInfo = .negated ∨ handlesRetainedInfoPerLawAndAgreement = .established := by
  cases retainsPersonalInfo <;> cases handlesRetainedInfoPerLawAndAgreement <;> decide

theorem art43_retained_violation_undetermined_iff (retainsPersonalInfo handlesRetainedInfoPerLawAndAgreement : FactStatus) :
    (art43RetainedHandling.expected retainsPersonalInfo handlesRetainedInfoPerLawAndAgreement).violated = .undetermined ↔
      retainsPersonalInfo ≠ .negated ∧ handlesRetainedInfoPerLawAndAgreement ≠ .established ∧
        (retainsPersonalInfo = .undetermined ∨ handlesRetainedInfoPerLawAndAgreement = .undetermined) := by
  cases retainsPersonalInfo <;> cases handlesRetainedInfoPerLawAndAgreement <;> decide

theorem art43_retained_boundaries :
    (art43RetainedHandling.expected .established .negated).violated = .established ∧
    (art43RetainedHandling.expected .established .established).violated = .negated ∧
    (art43RetainedHandling.expected .negated .negated).violated = .negated ∧
    (art43RetainedHandling.expected .established .negated).dutyApplies = .established := by
  decide

theorem art43_retained_unknown_boundaries :
    (art43RetainedHandling.expected .established .undetermined).violated = .undetermined ∧
    (art43RetainedHandling.expected .undetermined .negated).violated = .undetermined ∧
    (art43RetainedHandling.expected .undetermined .established).violated = .negated ∧
    (art43RetainedHandling.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第44条第1款：不得泄露、篡改、毁损其收集的个人信息。 -/
@[legal_model] def art44LeakTamperDestruct :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_048", "2026-01-01", 44, "1"⟩,
       "网络运营者不得泄露、篡改、毁损其收集的个人信息；未经被收集者同意，不得向他人提供个人信息。但是，经过处理无法识别特定个人且不能复原的除外。"⟩
     methods := [.literal]
     conclusion := "网络运营者（`networkOperator`）泄露、篡改、毁损其收集的个人信息（`leaksTampersOrDestroysCollectedPersonalInfo`）均确认时，违反第44条第1款禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第44条第1款不得泄露、篡改、毁损其收集的个人信息的禁止。网络运营者资格以及是否泄露、篡改、毁损其收集的个人信息作为外部事实提供；第44条第1款关于未经同意不得向他人提供个人信息及其匿名化例外不在本模型展开；第44条第2款技术措施与补救义务不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "网络运营者",
       "泄露、篡改、毁损其收集的个人信息"
     ] },
   fun networkOperator leaksTampersOrDestroysCollectedPersonalInfo =>
     networkOperator.and leaksTampersOrDestroysCollectedPersonalInfo⟩

theorem art44_iff (networkOperator leaksTampersOrDestroysCollectedPersonalInfo : FactStatus) :
    (art44LeakTamperDestruct.expected networkOperator leaksTampersOrDestroysCollectedPersonalInfo) = .established ↔
      networkOperator = .established ∧ leaksTampersOrDestroysCollectedPersonalInfo = .established := by
  cases networkOperator <;> cases leaksTampersOrDestroysCollectedPersonalInfo <;> decide

theorem art44_negated_iff (networkOperator leaksTampersOrDestroysCollectedPersonalInfo : FactStatus) :
    (art44LeakTamperDestruct.expected networkOperator leaksTampersOrDestroysCollectedPersonalInfo) = .negated ↔
      networkOperator = .negated ∨ leaksTampersOrDestroysCollectedPersonalInfo = .negated := by
  cases networkOperator <;> cases leaksTampersOrDestroysCollectedPersonalInfo <;> decide

theorem art44_undetermined_iff (networkOperator leaksTampersOrDestroysCollectedPersonalInfo : FactStatus) :
    (art44LeakTamperDestruct.expected networkOperator leaksTampersOrDestroysCollectedPersonalInfo) = .undetermined ↔
      networkOperator ≠ .negated ∧ leaksTampersOrDestroysCollectedPersonalInfo ≠ .negated ∧ (networkOperator = .undetermined ∨ leaksTampersOrDestroysCollectedPersonalInfo = .undetermined) := by
  cases networkOperator <;> cases leaksTampersOrDestroysCollectedPersonalInfo <;> decide

theorem art44_boundaries :
    art44LeakTamperDestruct.expected .established .established = .established ∧
    art44LeakTamperDestruct.expected .established .negated = .negated ∧
    art44LeakTamperDestruct.expected .negated .established = .negated ∧
    art44LeakTamperDestruct.expected .negated .negated = .negated := by
  decide

theorem art44_unknown_boundaries :
    art44LeakTamperDestruct.expected .established .undetermined = .undetermined ∧
    art44LeakTamperDestruct.expected .undetermined .established = .undetermined ∧
    art44LeakTamperDestruct.expected .negated .undetermined = .negated ∧
    art44LeakTamperDestruct.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第44条第1款：未经被收集者同意不得向他人提供个人信息（匿名化处理无法识别且不能复原的除外）的边界与违反。 -/
@[legal_model] structure Art44DisclosureOutcome where
  /-- 向他人提供个人信息时的同意或者匿名化前提成立。 -/
  dutyApplies : FactStatus
  /-- 向他人提供个人信息既未取得被收集者同意也不属于无法识别且不能复原的匿名化处理。 -/
  violated : FactStatus

@[legal_model] def art44Disclosure :
    LegalModel (FactStatus → FactStatus → Art44DisclosureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_048", "2026-01-01", 44, "1"⟩,
       "网络运营者不得泄露、篡改、毁损其收集的个人信息；未经被收集者同意，不得向他人提供个人信息。但是，经过处理无法识别特定个人且不能复原的除外。"⟩
     methods := [.literal]
     conclusion := "向他人提供其收集的个人信息（`providesCollectedPersonalInfoToOthers`）时，取得被收集者同意或者经过处理无法识别特定个人且不能复原的义务（`dutyApplies`）成立；义务成立而既未取得被收集者同意也不属于经过处理无法识别特定个人且不能复原（`consentObtainedOrIrreversiblyAnonymized` 明确否定）时违反（`violated`）成立；义务成立而上述条件是否满足未定时未定。"
     scopeNote := "只核第44条第1款未经被收集者同意不得向他人提供个人信息、经过处理无法识别特定个人且不能复原的除外的边界。是否向他人提供其收集的个人信息、是否取得被收集者同意、是否经过处理无法识别特定个人且不能复原作为外部事实提供；匿名化处理是否达到无法识别且不能复原的标准不在本模型展开；第44条第1款泄露、篡改、毁损禁止与第44条第2款补救义务不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "网络运营者向他人提供其收集的个人信息",
       "取得被收集者同意，或者经过处理无法识别特定个人且不能复原"
     ] },
   fun providesCollectedPersonalInfoToOthers consentObtainedOrIrreversiblyAnonymized =>
     { dutyApplies := providesCollectedPersonalInfoToOthers
       violated := providesCollectedPersonalInfoToOthers.and consentObtainedOrIrreversiblyAnonymized.not }⟩

theorem art44_disclosure_duty_iff (providesCollectedPersonalInfoToOthers consentObtainedOrIrreversiblyAnonymized : FactStatus) :
    (art44Disclosure.expected providesCollectedPersonalInfoToOthers consentObtainedOrIrreversiblyAnonymized).dutyApplies = .established ↔
      providesCollectedPersonalInfoToOthers = .established := by
  cases providesCollectedPersonalInfoToOthers <;> cases consentObtainedOrIrreversiblyAnonymized <;> decide

theorem art44_disclosure_duty_negated_iff (providesCollectedPersonalInfoToOthers consentObtainedOrIrreversiblyAnonymized : FactStatus) :
    (art44Disclosure.expected providesCollectedPersonalInfoToOthers consentObtainedOrIrreversiblyAnonymized).dutyApplies = .negated ↔
      providesCollectedPersonalInfoToOthers = .negated := by
  cases providesCollectedPersonalInfoToOthers <;> cases consentObtainedOrIrreversiblyAnonymized <;> decide

theorem art44_disclosure_duty_undetermined_iff (providesCollectedPersonalInfoToOthers consentObtainedOrIrreversiblyAnonymized : FactStatus) :
    (art44Disclosure.expected providesCollectedPersonalInfoToOthers consentObtainedOrIrreversiblyAnonymized).dutyApplies = .undetermined ↔
      providesCollectedPersonalInfoToOthers = .undetermined := by
  cases providesCollectedPersonalInfoToOthers <;> cases consentObtainedOrIrreversiblyAnonymized <;> decide

theorem art44_disclosure_violation_iff (providesCollectedPersonalInfoToOthers consentObtainedOrIrreversiblyAnonymized : FactStatus) :
    (art44Disclosure.expected providesCollectedPersonalInfoToOthers consentObtainedOrIrreversiblyAnonymized).violated = .established ↔
      providesCollectedPersonalInfoToOthers = .established ∧ consentObtainedOrIrreversiblyAnonymized = .negated := by
  cases providesCollectedPersonalInfoToOthers <;> cases consentObtainedOrIrreversiblyAnonymized <;> decide

theorem art44_disclosure_violation_negated_iff (providesCollectedPersonalInfoToOthers consentObtainedOrIrreversiblyAnonymized : FactStatus) :
    (art44Disclosure.expected providesCollectedPersonalInfoToOthers consentObtainedOrIrreversiblyAnonymized).violated = .negated ↔
      providesCollectedPersonalInfoToOthers = .negated ∨ consentObtainedOrIrreversiblyAnonymized = .established := by
  cases providesCollectedPersonalInfoToOthers <;> cases consentObtainedOrIrreversiblyAnonymized <;> decide

theorem art44_disclosure_violation_undetermined_iff (providesCollectedPersonalInfoToOthers consentObtainedOrIrreversiblyAnonymized : FactStatus) :
    (art44Disclosure.expected providesCollectedPersonalInfoToOthers consentObtainedOrIrreversiblyAnonymized).violated = .undetermined ↔
      providesCollectedPersonalInfoToOthers ≠ .negated ∧ consentObtainedOrIrreversiblyAnonymized ≠ .established ∧
        (providesCollectedPersonalInfoToOthers = .undetermined ∨ consentObtainedOrIrreversiblyAnonymized = .undetermined) := by
  cases providesCollectedPersonalInfoToOthers <;> cases consentObtainedOrIrreversiblyAnonymized <;> decide

theorem art44_disclosure_boundaries :
    (art44Disclosure.expected .established .negated).violated = .established ∧
    (art44Disclosure.expected .established .established).violated = .negated ∧
    (art44Disclosure.expected .negated .negated).violated = .negated ∧
    (art44Disclosure.expected .established .negated).dutyApplies = .established := by
  decide

theorem art44_disclosure_unknown_boundaries :
    (art44Disclosure.expected .established .undetermined).violated = .undetermined ∧
    (art44Disclosure.expected .undetermined .negated).violated = .undetermined ∧
    (art44Disclosure.expected .undetermined .established).violated = .negated ∧
    (art44Disclosure.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第44条第2款：采取技术措施和其他必要措施确保个人信息安全的义务与违反。 -/
@[legal_model] structure Art44SecurityMeasuresOutcome where
  /-- 采取技术措施和其他必要措施确保个人信息安全的义务成立。 -/
  dutyApplies : FactStatus
  /-- 未采取技术措施和其他必要措施确保其收集的个人信息安全、防止泄露毁损丢失。 -/
  violated : FactStatus

@[legal_model] def art44SecurityMeasures :
    LegalModel (FactStatus → FactStatus → Art44SecurityMeasuresOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_048", "2026-01-01", 44, "2"⟩,
       "网络运营者应当采取技术措施和其他必要措施，确保其收集的个人信息安全，防止信息泄露、毁损、丢失。在发生或者可能发生个人信息泄露、毁损、丢失的情况时，应当立即采取补救措施，按照规定及时告知用户并向有关主管部门报告。"⟩
     methods := [.literal]
     conclusion := "收集个人信息（`collectsPersonalInfo`）时，采取技术措施和其他必要措施确保其收集的个人信息安全、防止信息泄露、毁损、丢失的义务（`dutyApplies`）成立；义务成立而未采取技术措施和其他必要措施（`adoptsTechnicalAndOtherNecessaryMeasures` 明确否定）时违反（`violated`）成立；义务成立而是否采取必要措施未定时未定。"
     scopeNote := "只核第44条第2款采取技术措施和其他必要措施确保其收集的个人信息安全、防止信息泄露、毁损、丢失的义务。是否收集个人信息、是否采取技术措施和其他必要措施作为外部事实提供；具体技术标准、等级保护要求不在本模型展开；第44条第2款泄露、毁损、丢失后的补救、告知与报告义务不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "网络运营者收集个人信息",
       "采取技术措施和其他必要措施，确保其收集的个人信息安全，防止信息泄露、毁损、丢失"
     ] },
   fun collectsPersonalInfo adoptsTechnicalAndOtherNecessaryMeasures =>
     { dutyApplies := collectsPersonalInfo
       violated := collectsPersonalInfo.and adoptsTechnicalAndOtherNecessaryMeasures.not }⟩

theorem art44_measures_duty_iff (collectsPersonalInfo adoptsTechnicalAndOtherNecessaryMeasures : FactStatus) :
    (art44SecurityMeasures.expected collectsPersonalInfo adoptsTechnicalAndOtherNecessaryMeasures).dutyApplies = .established ↔
      collectsPersonalInfo = .established := by
  cases collectsPersonalInfo <;> cases adoptsTechnicalAndOtherNecessaryMeasures <;> decide

theorem art44_measures_duty_negated_iff (collectsPersonalInfo adoptsTechnicalAndOtherNecessaryMeasures : FactStatus) :
    (art44SecurityMeasures.expected collectsPersonalInfo adoptsTechnicalAndOtherNecessaryMeasures).dutyApplies = .negated ↔
      collectsPersonalInfo = .negated := by
  cases collectsPersonalInfo <;> cases adoptsTechnicalAndOtherNecessaryMeasures <;> decide

theorem art44_measures_duty_undetermined_iff (collectsPersonalInfo adoptsTechnicalAndOtherNecessaryMeasures : FactStatus) :
    (art44SecurityMeasures.expected collectsPersonalInfo adoptsTechnicalAndOtherNecessaryMeasures).dutyApplies = .undetermined ↔
      collectsPersonalInfo = .undetermined := by
  cases collectsPersonalInfo <;> cases adoptsTechnicalAndOtherNecessaryMeasures <;> decide

theorem art44_measures_violation_iff (collectsPersonalInfo adoptsTechnicalAndOtherNecessaryMeasures : FactStatus) :
    (art44SecurityMeasures.expected collectsPersonalInfo adoptsTechnicalAndOtherNecessaryMeasures).violated = .established ↔
      collectsPersonalInfo = .established ∧ adoptsTechnicalAndOtherNecessaryMeasures = .negated := by
  cases collectsPersonalInfo <;> cases adoptsTechnicalAndOtherNecessaryMeasures <;> decide

theorem art44_measures_violation_negated_iff (collectsPersonalInfo adoptsTechnicalAndOtherNecessaryMeasures : FactStatus) :
    (art44SecurityMeasures.expected collectsPersonalInfo adoptsTechnicalAndOtherNecessaryMeasures).violated = .negated ↔
      collectsPersonalInfo = .negated ∨ adoptsTechnicalAndOtherNecessaryMeasures = .established := by
  cases collectsPersonalInfo <;> cases adoptsTechnicalAndOtherNecessaryMeasures <;> decide

theorem art44_measures_violation_undetermined_iff (collectsPersonalInfo adoptsTechnicalAndOtherNecessaryMeasures : FactStatus) :
    (art44SecurityMeasures.expected collectsPersonalInfo adoptsTechnicalAndOtherNecessaryMeasures).violated = .undetermined ↔
      collectsPersonalInfo ≠ .negated ∧ adoptsTechnicalAndOtherNecessaryMeasures ≠ .established ∧
        (collectsPersonalInfo = .undetermined ∨ adoptsTechnicalAndOtherNecessaryMeasures = .undetermined) := by
  cases collectsPersonalInfo <;> cases adoptsTechnicalAndOtherNecessaryMeasures <;> decide

theorem art44_measures_boundaries :
    (art44SecurityMeasures.expected .established .negated).violated = .established ∧
    (art44SecurityMeasures.expected .established .established).violated = .negated ∧
    (art44SecurityMeasures.expected .negated .negated).violated = .negated ∧
    (art44SecurityMeasures.expected .established .negated).dutyApplies = .established := by
  decide

theorem art44_measures_unknown_boundaries :
    (art44SecurityMeasures.expected .established .undetermined).violated = .undetermined ∧
    (art44SecurityMeasures.expected .undetermined .negated).violated = .undetermined ∧
    (art44SecurityMeasures.expected .undetermined .established).violated = .negated ∧
    (art44SecurityMeasures.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第44条第2款：发生或者可能发生个人信息泄露、毁损、丢失时立即补救、及时告知并报告的义务与违反。 -/
@[legal_model] structure Art44BreachResponseOutcome where
  /-- 发生或者可能发生泄露、毁损、丢失时的补救、告知与报告义务成立。 -/
  dutyApplies : FactStatus
  /-- 发生或者可能发生泄露、毁损、丢失时未立即补救、及时告知用户或者未向有关主管部门报告。 -/
  violated : FactStatus

@[legal_model] def art44BreachResponse :
    LegalModel (FactStatus → FactStatus → Art44BreachResponseOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_048", "2026-01-01", 44, "2"⟩,
       "网络运营者应当采取技术措施和其他必要措施，确保其收集的个人信息安全，防止信息泄露、毁损、丢失。在发生或者可能发生个人信息泄露、毁损、丢失的情况时，应当立即采取补救措施，按照规定及时告知用户并向有关主管部门报告。"⟩
     methods := [.literal]
     conclusion := "发生或者可能发生个人信息泄露、毁损、丢失（`leakDestructionOrLossOccursOrMayOccur`）时，立即采取补救措施、按照规定及时告知用户并向有关主管部门报告的义务（`dutyApplies`）成立；义务成立而未立即采取补救措施、未按照规定及时告知用户或者未向有关主管部门报告（`takesRemedialMeasuresNotifiesUsersAndReports` 明确否定）时违反（`violated`）成立；义务成立而是否采取补救措施、告知用户并报告未定时未定。"
     scopeNote := "只核第44条第2款发生或者可能发生个人信息泄露、毁损、丢失时的补救、告知用户与报告义务。是否发生或者可能发生泄露、毁损、丢失，是否立即采取补救措施、按照规定及时告知用户并向有关主管部门报告作为外部事实提供；“按照规定”的具体时限与程序不在本模型展开；第44条第2款技术措施义务不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "发生或者可能发生个人信息泄露、毁损、丢失的情况",
       "立即采取补救措施，按照规定及时告知用户并向有关主管部门报告"
     ] },
   fun leakDestructionOrLossOccursOrMayOccur takesRemedialMeasuresNotifiesUsersAndReports =>
     { dutyApplies := leakDestructionOrLossOccursOrMayOccur
       violated := leakDestructionOrLossOccursOrMayOccur.and takesRemedialMeasuresNotifiesUsersAndReports.not }⟩

theorem art44_response_duty_iff (leakDestructionOrLossOccursOrMayOccur takesRemedialMeasuresNotifiesUsersAndReports : FactStatus) :
    (art44BreachResponse.expected leakDestructionOrLossOccursOrMayOccur takesRemedialMeasuresNotifiesUsersAndReports).dutyApplies = .established ↔
      leakDestructionOrLossOccursOrMayOccur = .established := by
  cases leakDestructionOrLossOccursOrMayOccur <;> cases takesRemedialMeasuresNotifiesUsersAndReports <;> decide

theorem art44_response_duty_negated_iff (leakDestructionOrLossOccursOrMayOccur takesRemedialMeasuresNotifiesUsersAndReports : FactStatus) :
    (art44BreachResponse.expected leakDestructionOrLossOccursOrMayOccur takesRemedialMeasuresNotifiesUsersAndReports).dutyApplies = .negated ↔
      leakDestructionOrLossOccursOrMayOccur = .negated := by
  cases leakDestructionOrLossOccursOrMayOccur <;> cases takesRemedialMeasuresNotifiesUsersAndReports <;> decide

theorem art44_response_duty_undetermined_iff (leakDestructionOrLossOccursOrMayOccur takesRemedialMeasuresNotifiesUsersAndReports : FactStatus) :
    (art44BreachResponse.expected leakDestructionOrLossOccursOrMayOccur takesRemedialMeasuresNotifiesUsersAndReports).dutyApplies = .undetermined ↔
      leakDestructionOrLossOccursOrMayOccur = .undetermined := by
  cases leakDestructionOrLossOccursOrMayOccur <;> cases takesRemedialMeasuresNotifiesUsersAndReports <;> decide

theorem art44_response_violation_iff (leakDestructionOrLossOccursOrMayOccur takesRemedialMeasuresNotifiesUsersAndReports : FactStatus) :
    (art44BreachResponse.expected leakDestructionOrLossOccursOrMayOccur takesRemedialMeasuresNotifiesUsersAndReports).violated = .established ↔
      leakDestructionOrLossOccursOrMayOccur = .established ∧ takesRemedialMeasuresNotifiesUsersAndReports = .negated := by
  cases leakDestructionOrLossOccursOrMayOccur <;> cases takesRemedialMeasuresNotifiesUsersAndReports <;> decide

theorem art44_response_violation_negated_iff (leakDestructionOrLossOccursOrMayOccur takesRemedialMeasuresNotifiesUsersAndReports : FactStatus) :
    (art44BreachResponse.expected leakDestructionOrLossOccursOrMayOccur takesRemedialMeasuresNotifiesUsersAndReports).violated = .negated ↔
      leakDestructionOrLossOccursOrMayOccur = .negated ∨ takesRemedialMeasuresNotifiesUsersAndReports = .established := by
  cases leakDestructionOrLossOccursOrMayOccur <;> cases takesRemedialMeasuresNotifiesUsersAndReports <;> decide

theorem art44_response_violation_undetermined_iff (leakDestructionOrLossOccursOrMayOccur takesRemedialMeasuresNotifiesUsersAndReports : FactStatus) :
    (art44BreachResponse.expected leakDestructionOrLossOccursOrMayOccur takesRemedialMeasuresNotifiesUsersAndReports).violated = .undetermined ↔
      leakDestructionOrLossOccursOrMayOccur ≠ .negated ∧ takesRemedialMeasuresNotifiesUsersAndReports ≠ .established ∧
        (leakDestructionOrLossOccursOrMayOccur = .undetermined ∨ takesRemedialMeasuresNotifiesUsersAndReports = .undetermined) := by
  cases leakDestructionOrLossOccursOrMayOccur <;> cases takesRemedialMeasuresNotifiesUsersAndReports <;> decide

theorem art44_response_boundaries :
    (art44BreachResponse.expected .established .negated).violated = .established ∧
    (art44BreachResponse.expected .established .established).violated = .negated ∧
    (art44BreachResponse.expected .negated .negated).violated = .negated ∧
    (art44BreachResponse.expected .established .negated).dutyApplies = .established := by
  decide

theorem art44_response_unknown_boundaries :
    (art44BreachResponse.expected .established .undetermined).violated = .undetermined ∧
    (art44BreachResponse.expected .undetermined .negated).violated = .undetermined ∧
    (art44BreachResponse.expected .undetermined .established).violated = .negated ∧
    (art44BreachResponse.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第45条：个人要求删除或者更正其个人信息时网络运营者采取措施的义务与违反。 -/
@[legal_model] structure Art45DeletionCorrectionOutcome where
  /-- 个人要求删除或者更正时的删除、更正义务成立。 -/
  dutyApplies : FactStatus
  /-- 个人要求删除或者更正时网络运营者未采取措施予以删除或者更正。 -/
  violated : FactStatus

@[legal_model] def art45DeletionCorrection :
    LegalModel (FactStatus → FactStatus → Art45DeletionCorrectionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_048", "2026-01-01", 45, "1"⟩,
       "个人发现网络运营者违反法律、行政法规的规定或者双方的约定收集、使用其个人信息的，有权要求网络运营者删除其个人信息；发现网络运营者收集、存储的其个人信息有错误的，有权要求网络运营者予以更正。网络运营者应当采取措施予以删除或者更正。"⟩
     methods := [.literal]
     conclusion := "个人要求网络运营者删除其个人信息，或者要求更正其收集、存储的有错误的信息（`requestsDeletionOrCorrection`）时，网络运营者采取措施予以删除或者更正的义务（`dutyApplies`）成立；义务成立而未采取措施予以删除或者更正（`takesMeasuresToDeleteOrCorrect` 明确否定）时违反（`violated`）成立；义务成立而是否采取措施未定时未定。"
     scopeNote := "只核第45条个人要求删除或者更正时网络运营者采取措施的义务。个人是否提出删除或者更正要求、网络运营者是否采取措施予以删除或者更正作为外部事实提供；个人是否有权要求删除或者更正的前提（网络运营者违反法律、行政法规规定或者双方约定收集、使用，或者信息有错误）作为外部事实提供；删除、更正的具体程序与期限不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "个人要求网络运营者删除其个人信息，或者要求更正其收集、存储的有错误的信息",
       "网络运营者采取措施予以删除或者更正"
     ] },
   fun requestsDeletionOrCorrection takesMeasuresToDeleteOrCorrect =>
     { dutyApplies := requestsDeletionOrCorrection
       violated := requestsDeletionOrCorrection.and takesMeasuresToDeleteOrCorrect.not }⟩

theorem art45_duty_iff (requestsDeletionOrCorrection takesMeasuresToDeleteOrCorrect : FactStatus) :
    (art45DeletionCorrection.expected requestsDeletionOrCorrection takesMeasuresToDeleteOrCorrect).dutyApplies = .established ↔
      requestsDeletionOrCorrection = .established := by
  cases requestsDeletionOrCorrection <;> cases takesMeasuresToDeleteOrCorrect <;> decide

theorem art45_duty_negated_iff (requestsDeletionOrCorrection takesMeasuresToDeleteOrCorrect : FactStatus) :
    (art45DeletionCorrection.expected requestsDeletionOrCorrection takesMeasuresToDeleteOrCorrect).dutyApplies = .negated ↔
      requestsDeletionOrCorrection = .negated := by
  cases requestsDeletionOrCorrection <;> cases takesMeasuresToDeleteOrCorrect <;> decide

theorem art45_duty_undetermined_iff (requestsDeletionOrCorrection takesMeasuresToDeleteOrCorrect : FactStatus) :
    (art45DeletionCorrection.expected requestsDeletionOrCorrection takesMeasuresToDeleteOrCorrect).dutyApplies = .undetermined ↔
      requestsDeletionOrCorrection = .undetermined := by
  cases requestsDeletionOrCorrection <;> cases takesMeasuresToDeleteOrCorrect <;> decide

theorem art45_violation_iff (requestsDeletionOrCorrection takesMeasuresToDeleteOrCorrect : FactStatus) :
    (art45DeletionCorrection.expected requestsDeletionOrCorrection takesMeasuresToDeleteOrCorrect).violated = .established ↔
      requestsDeletionOrCorrection = .established ∧ takesMeasuresToDeleteOrCorrect = .negated := by
  cases requestsDeletionOrCorrection <;> cases takesMeasuresToDeleteOrCorrect <;> decide

theorem art45_violation_negated_iff (requestsDeletionOrCorrection takesMeasuresToDeleteOrCorrect : FactStatus) :
    (art45DeletionCorrection.expected requestsDeletionOrCorrection takesMeasuresToDeleteOrCorrect).violated = .negated ↔
      requestsDeletionOrCorrection = .negated ∨ takesMeasuresToDeleteOrCorrect = .established := by
  cases requestsDeletionOrCorrection <;> cases takesMeasuresToDeleteOrCorrect <;> decide

theorem art45_violation_undetermined_iff (requestsDeletionOrCorrection takesMeasuresToDeleteOrCorrect : FactStatus) :
    (art45DeletionCorrection.expected requestsDeletionOrCorrection takesMeasuresToDeleteOrCorrect).violated = .undetermined ↔
      requestsDeletionOrCorrection ≠ .negated ∧ takesMeasuresToDeleteOrCorrect ≠ .established ∧
        (requestsDeletionOrCorrection = .undetermined ∨ takesMeasuresToDeleteOrCorrect = .undetermined) := by
  cases requestsDeletionOrCorrection <;> cases takesMeasuresToDeleteOrCorrect <;> decide

theorem art45_boundaries :
    (art45DeletionCorrection.expected .established .negated).violated = .established ∧
    (art45DeletionCorrection.expected .established .established).violated = .negated ∧
    (art45DeletionCorrection.expected .negated .negated).violated = .negated ∧
    (art45DeletionCorrection.expected .established .negated).dutyApplies = .established := by
  decide

theorem art45_unknown_boundaries :
    (art45DeletionCorrection.expected .established .undetermined).violated = .undetermined ∧
    (art45DeletionCorrection.expected .undetermined .negated).violated = .undetermined ∧
    (art45DeletionCorrection.expected .undetermined .established).violated = .negated ∧
    (art45DeletionCorrection.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第46条：不得窃取或者以其他非法方式获取个人信息，不得非法出售或者非法向他人提供个人信息。 -/
@[legal_model] def art46IllegalAcquisition :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_048", "2026-01-01", 46, "1"⟩,
       "任何个人和组织不得窃取或者以其他非法方式获取个人信息，不得非法出售或者非法向他人提供个人信息。"⟩
     methods := [.literal]
     conclusion := "任何个人和组织（`personOrOrganization`）窃取或者以其他非法方式获取个人信息，或者非法出售、非法向他人提供个人信息（`stealsOrIllegallyObtainsOrProvidesPersonalInfo`）均确认时，违反第46条禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第46条任何个人和组织不得窃取或者以其他非法方式获取个人信息、不得非法出售或者非法向他人提供个人信息的禁止。是否实施窃取或者以其他非法方式获取、非法出售或者非法向他人提供个人信息的行为作为外部事实提供；“非法”“非法向他人提供”的界定不在本模型展开；网络运营者与监督管理部门的其他义务不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "任何个人和组织",
       "窃取或者以其他非法方式获取个人信息，或者非法出售、非法向他人提供个人信息"
     ] },
   fun personOrOrganization stealsOrIllegallyObtainsOrProvidesPersonalInfo =>
     personOrOrganization.and stealsOrIllegallyObtainsOrProvidesPersonalInfo⟩

theorem art46_iff (personOrOrganization stealsOrIllegallyObtainsOrProvidesPersonalInfo : FactStatus) :
    (art46IllegalAcquisition.expected personOrOrganization stealsOrIllegallyObtainsOrProvidesPersonalInfo) = .established ↔
      personOrOrganization = .established ∧ stealsOrIllegallyObtainsOrProvidesPersonalInfo = .established := by
  cases personOrOrganization <;> cases stealsOrIllegallyObtainsOrProvidesPersonalInfo <;> decide

theorem art46_negated_iff (personOrOrganization stealsOrIllegallyObtainsOrProvidesPersonalInfo : FactStatus) :
    (art46IllegalAcquisition.expected personOrOrganization stealsOrIllegallyObtainsOrProvidesPersonalInfo) = .negated ↔
      personOrOrganization = .negated ∨ stealsOrIllegallyObtainsOrProvidesPersonalInfo = .negated := by
  cases personOrOrganization <;> cases stealsOrIllegallyObtainsOrProvidesPersonalInfo <;> decide

theorem art46_undetermined_iff (personOrOrganization stealsOrIllegallyObtainsOrProvidesPersonalInfo : FactStatus) :
    (art46IllegalAcquisition.expected personOrOrganization stealsOrIllegallyObtainsOrProvidesPersonalInfo) = .undetermined ↔
      personOrOrganization ≠ .negated ∧ stealsOrIllegallyObtainsOrProvidesPersonalInfo ≠ .negated ∧ (personOrOrganization = .undetermined ∨ stealsOrIllegallyObtainsOrProvidesPersonalInfo = .undetermined) := by
  cases personOrOrganization <;> cases stealsOrIllegallyObtainsOrProvidesPersonalInfo <;> decide

theorem art46_boundaries :
    art46IllegalAcquisition.expected .established .established = .established ∧
    art46IllegalAcquisition.expected .established .negated = .negated ∧
    art46IllegalAcquisition.expected .negated .established = .negated ∧
    art46IllegalAcquisition.expected .negated .negated = .negated := by
  decide

theorem art46_unknown_boundaries :
    art46IllegalAcquisition.expected .established .undetermined = .undetermined ∧
    art46IllegalAcquisition.expected .undetermined .established = .undetermined ∧
    art46IllegalAcquisition.expected .negated .undetermined = .negated ∧
    art46IllegalAcquisition.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第47条：依法负有网络安全监督管理职责的部门及其工作人员对知悉的个人信息、隐私和商业秘密的保密义务。 -/
@[legal_model] def art47SupervisionConfidentiality :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_048", "2026-01-01", 47, "1"⟩,
       "依法负有网络安全监督管理职责的部门及其工作人员，必须对在履行职责中知悉的个人信息、隐私和商业秘密严格保密，不得泄露、出售或者非法向他人提供。"⟩
     methods := [.literal]
     conclusion := "依法负有网络安全监督管理职责的部门及其工作人员（`supervisionDepartmentOrStaff`）泄露、出售或者非法向他人提供在履行职责中知悉的个人信息、隐私和商业秘密（`leaksSellsOrIllegallyProvidesKnownSecrets`）均确认时，违反第47条禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第47条依法负有网络安全监督管理职责的部门及其工作人员对在履行职责中知悉的个人信息、隐私和商业秘密严格保密、不得泄露、出售或者非法向他人提供的禁止。相关部门或者工作人员身份以及是否泄露、出售或者非法向他人提供作为外部事实提供；“严格保密”的具体标准不在本模型展开；网络运营者的义务不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "依法负有网络安全监督管理职责的部门及其工作人员",
       "泄露、出售或者非法向他人提供在履行职责中知悉的个人信息、隐私和商业秘密"
     ] },
   fun supervisionDepartmentOrStaff leaksSellsOrIllegallyProvidesKnownSecrets =>
     supervisionDepartmentOrStaff.and leaksSellsOrIllegallyProvidesKnownSecrets⟩

theorem art47_iff (supervisionDepartmentOrStaff leaksSellsOrIllegallyProvidesKnownSecrets : FactStatus) :
    (art47SupervisionConfidentiality.expected supervisionDepartmentOrStaff leaksSellsOrIllegallyProvidesKnownSecrets) = .established ↔
      supervisionDepartmentOrStaff = .established ∧ leaksSellsOrIllegallyProvidesKnownSecrets = .established := by
  cases supervisionDepartmentOrStaff <;> cases leaksSellsOrIllegallyProvidesKnownSecrets <;> decide

theorem art47_negated_iff (supervisionDepartmentOrStaff leaksSellsOrIllegallyProvidesKnownSecrets : FactStatus) :
    (art47SupervisionConfidentiality.expected supervisionDepartmentOrStaff leaksSellsOrIllegallyProvidesKnownSecrets) = .negated ↔
      supervisionDepartmentOrStaff = .negated ∨ leaksSellsOrIllegallyProvidesKnownSecrets = .negated := by
  cases supervisionDepartmentOrStaff <;> cases leaksSellsOrIllegallyProvidesKnownSecrets <;> decide

theorem art47_undetermined_iff (supervisionDepartmentOrStaff leaksSellsOrIllegallyProvidesKnownSecrets : FactStatus) :
    (art47SupervisionConfidentiality.expected supervisionDepartmentOrStaff leaksSellsOrIllegallyProvidesKnownSecrets) = .undetermined ↔
      supervisionDepartmentOrStaff ≠ .negated ∧ leaksSellsOrIllegallyProvidesKnownSecrets ≠ .negated ∧ (supervisionDepartmentOrStaff = .undetermined ∨ leaksSellsOrIllegallyProvidesKnownSecrets = .undetermined) := by
  cases supervisionDepartmentOrStaff <;> cases leaksSellsOrIllegallyProvidesKnownSecrets <;> decide

theorem art47_boundaries :
    art47SupervisionConfidentiality.expected .established .established = .established ∧
    art47SupervisionConfidentiality.expected .established .negated = .negated ∧
    art47SupervisionConfidentiality.expected .negated .established = .negated ∧
    art47SupervisionConfidentiality.expected .negated .negated = .negated := by
  decide

theorem art47_unknown_boundaries :
    art47SupervisionConfidentiality.expected .established .undetermined = .undetermined ∧
    art47SupervisionConfidentiality.expected .undetermined .established = .undetermined ∧
    art47SupervisionConfidentiality.expected .negated .undetermined = .negated ∧
    art47SupervisionConfidentiality.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第48条：不得设立用于实施违法犯罪活动的网站、通讯群组。 -/
@[legal_model] def art48IllegalSite :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_048", "2026-01-01", 48, "1"⟩,
       "任何个人和组织应当对其使用网络的行为负责，不得设立用于实施诈骗，传授犯罪方法，制作或者销售违禁物品、管制物品等违法犯罪活动的网站、通讯群组，不得利用网络发布涉及实施诈骗，制作或者销售违禁物品、管制物品以及其他违法犯罪活动的信息。"⟩
     methods := [.literal]
     conclusion := "任何个人和组织（`personOrOrganization`）设立用于实施诈骗，传授犯罪方法，制作或者销售违禁物品、管制物品等违法犯罪活动的网站、通讯群组（`establishesSiteOrGroupForIllegalCriminalActivities`）均确认时，违反第48条禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第48条任何个人和组织不得设立用于实施诈骗，传授犯罪方法，制作或者销售违禁物品、管制物品等违法犯罪活动的网站、通讯群组的禁止。是否设立上述网站、通讯群组以及其是否用于该等违法犯罪活动作为外部事实提供；第48条不得利用网络发布涉及实施诈骗等违法犯罪活动信息另行建模；网络运营者对用户发布信息的管理义务不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "任何个人和组织",
       "设立用于实施诈骗，传授犯罪方法，制作或者销售违禁物品、管制物品等违法犯罪活动的网站、通讯群组"
     ] },
   fun personOrOrganization establishesSiteOrGroupForIllegalCriminalActivities =>
     personOrOrganization.and establishesSiteOrGroupForIllegalCriminalActivities⟩

theorem art48_iff (personOrOrganization establishesSiteOrGroupForIllegalCriminalActivities : FactStatus) :
    (art48IllegalSite.expected personOrOrganization establishesSiteOrGroupForIllegalCriminalActivities) = .established ↔
      personOrOrganization = .established ∧ establishesSiteOrGroupForIllegalCriminalActivities = .established := by
  cases personOrOrganization <;> cases establishesSiteOrGroupForIllegalCriminalActivities <;> decide

theorem art48_negated_iff (personOrOrganization establishesSiteOrGroupForIllegalCriminalActivities : FactStatus) :
    (art48IllegalSite.expected personOrOrganization establishesSiteOrGroupForIllegalCriminalActivities) = .negated ↔
      personOrOrganization = .negated ∨ establishesSiteOrGroupForIllegalCriminalActivities = .negated := by
  cases personOrOrganization <;> cases establishesSiteOrGroupForIllegalCriminalActivities <;> decide

theorem art48_undetermined_iff (personOrOrganization establishesSiteOrGroupForIllegalCriminalActivities : FactStatus) :
    (art48IllegalSite.expected personOrOrganization establishesSiteOrGroupForIllegalCriminalActivities) = .undetermined ↔
      personOrOrganization ≠ .negated ∧ establishesSiteOrGroupForIllegalCriminalActivities ≠ .negated ∧ (personOrOrganization = .undetermined ∨ establishesSiteOrGroupForIllegalCriminalActivities = .undetermined) := by
  cases personOrOrganization <;> cases establishesSiteOrGroupForIllegalCriminalActivities <;> decide

theorem art48_boundaries :
    art48IllegalSite.expected .established .established = .established ∧
    art48IllegalSite.expected .established .negated = .negated ∧
    art48IllegalSite.expected .negated .established = .negated ∧
    art48IllegalSite.expected .negated .negated = .negated := by
  decide

theorem art48_unknown_boundaries :
    art48IllegalSite.expected .established .undetermined = .undetermined ∧
    art48IllegalSite.expected .undetermined .established = .undetermined ∧
    art48IllegalSite.expected .negated .undetermined = .negated ∧
    art48IllegalSite.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第48条：不得利用网络发布涉及实施诈骗、制作或者销售违禁物品、管制物品等违法犯罪活动的信息。 -/
@[legal_model] def art48IllegalInfo :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_048", "2026-01-01", 48, "1"⟩,
       "任何个人和组织应当对其使用网络的行为负责，不得设立用于实施诈骗，传授犯罪方法，制作或者销售违禁物品、管制物品等违法犯罪活动的网站、通讯群组，不得利用网络发布涉及实施诈骗，制作或者销售违禁物品、管制物品以及其他违法犯罪活动的信息。"⟩
     methods := [.literal]
     conclusion := "任何个人和组织（`personOrOrganization`）利用网络发布涉及实施诈骗，制作或者销售违禁物品、管制物品以及其他违法犯罪活动的信息（`publishesIllegalCriminalInfoViaNetwork`）均确认时，违反第48条禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第48条任何个人和组织不得利用网络发布涉及实施诈骗，制作或者销售违禁物品、管制物品以及其他违法犯罪活动信息的禁止。是否利用网络发布上述信息作为外部事实提供；第48条不得设立用于实施违法犯罪活动的网站、通讯群组的禁止另行建模；网络运营者对用户发布信息的管理义务不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "任何个人和组织",
       "利用网络发布涉及实施诈骗，制作或者销售违禁物品、管制物品以及其他违法犯罪活动的信息"
     ] },
   fun personOrOrganization publishesIllegalCriminalInfoViaNetwork =>
     personOrOrganization.and publishesIllegalCriminalInfoViaNetwork⟩

theorem art48_info_iff (personOrOrganization publishesIllegalCriminalInfoViaNetwork : FactStatus) :
    (art48IllegalInfo.expected personOrOrganization publishesIllegalCriminalInfoViaNetwork) = .established ↔
      personOrOrganization = .established ∧ publishesIllegalCriminalInfoViaNetwork = .established := by
  cases personOrOrganization <;> cases publishesIllegalCriminalInfoViaNetwork <;> decide

theorem art48_info_negated_iff (personOrOrganization publishesIllegalCriminalInfoViaNetwork : FactStatus) :
    (art48IllegalInfo.expected personOrOrganization publishesIllegalCriminalInfoViaNetwork) = .negated ↔
      personOrOrganization = .negated ∨ publishesIllegalCriminalInfoViaNetwork = .negated := by
  cases personOrOrganization <;> cases publishesIllegalCriminalInfoViaNetwork <;> decide

theorem art48_info_undetermined_iff (personOrOrganization publishesIllegalCriminalInfoViaNetwork : FactStatus) :
    (art48IllegalInfo.expected personOrOrganization publishesIllegalCriminalInfoViaNetwork) = .undetermined ↔
      personOrOrganization ≠ .negated ∧ publishesIllegalCriminalInfoViaNetwork ≠ .negated ∧ (personOrOrganization = .undetermined ∨ publishesIllegalCriminalInfoViaNetwork = .undetermined) := by
  cases personOrOrganization <;> cases publishesIllegalCriminalInfoViaNetwork <;> decide

theorem art48_info_boundaries :
    art48IllegalInfo.expected .established .established = .established ∧
    art48IllegalInfo.expected .established .negated = .negated ∧
    art48IllegalInfo.expected .negated .established = .negated ∧
    art48IllegalInfo.expected .negated .negated = .negated := by
  decide

theorem art48_info_unknown_boundaries :
    art48IllegalInfo.expected .established .undetermined = .undetermined ∧
    art48IllegalInfo.expected .undetermined .established = .undetermined ∧
    art48IllegalInfo.expected .negated .undetermined = .negated ∧
    art48IllegalInfo.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第49条：网络运营者发现法律、行政法规禁止发布或者传输的信息时的处置、记录与报告义务与违反。 -/
@[legal_model] structure Art49IllegalInfoHandlingOutcome where
  /-- 发现禁止发布或者传输信息时的停止传输、消除、保存记录与报告义务成立。 -/
  dutyApplies : FactStatus
  /-- 发现禁止发布或者传输的信息而未停止传输、消除处置、保存记录或者报告。 -/
  violated : FactStatus

@[legal_model] def art49IllegalInfoHandling :
    LegalModel (FactStatus → FactStatus → Art49IllegalInfoHandlingOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_048", "2026-01-01", 49, "1"⟩,
       "网络运营者应当加强对其用户发布的信息的管理，发现法律、行政法规禁止发布或者传输的信息的，应当立即停止传输该信息，采取消除等处置措施，防止信息扩散，保存有关记录，并向有关主管部门报告。"⟩
     methods := [.literal]
     conclusion := "网络运营者发现其用户发布法律、行政法规禁止发布或者传输的信息（`networkOperatorFindsProhibitedInfo`）时，立即停止传输该信息，采取消除等处置措施，防止信息扩散，保存有关记录，并向有关主管部门报告的义务（`dutyApplies`）成立；义务成立而未停止传输、未采取消除等处置措施、未保存有关记录或者未向有关主管部门报告（`stopsTransmitsEliminatesKeepsRecordsAndReports` 明确否定）时违反（`violated`）成立；义务成立而是否履行上述义务未定时未定。"
     scopeNote := "只核第49条网络运营者发现法律、行政法规禁止发布或者传输的信息时的停止传输、消除处置、防止扩散、保存记录与报告义务。是否发现禁止发布或者传输的信息、是否履行上述义务作为外部事实提供；网络运营者主动管理用户发布信息的其他义务不在本模型展开；第52条国家网信部门和有关部门的处置职责不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "网络运营者发现其用户发布法律、行政法规禁止发布或者传输的信息",
       "立即停止传输该信息，采取消除等处置措施，防止信息扩散，保存有关记录，并向有关主管部门报告"
     ] },
   fun networkOperatorFindsProhibitedInfo stopsTransmitsEliminatesKeepsRecordsAndReports =>
     { dutyApplies := networkOperatorFindsProhibitedInfo
       violated := networkOperatorFindsProhibitedInfo.and stopsTransmitsEliminatesKeepsRecordsAndReports.not }⟩

theorem art49_duty_iff (networkOperatorFindsProhibitedInfo stopsTransmitsEliminatesKeepsRecordsAndReports : FactStatus) :
    (art49IllegalInfoHandling.expected networkOperatorFindsProhibitedInfo stopsTransmitsEliminatesKeepsRecordsAndReports).dutyApplies = .established ↔
      networkOperatorFindsProhibitedInfo = .established := by
  cases networkOperatorFindsProhibitedInfo <;> cases stopsTransmitsEliminatesKeepsRecordsAndReports <;> decide

theorem art49_duty_negated_iff (networkOperatorFindsProhibitedInfo stopsTransmitsEliminatesKeepsRecordsAndReports : FactStatus) :
    (art49IllegalInfoHandling.expected networkOperatorFindsProhibitedInfo stopsTransmitsEliminatesKeepsRecordsAndReports).dutyApplies = .negated ↔
      networkOperatorFindsProhibitedInfo = .negated := by
  cases networkOperatorFindsProhibitedInfo <;> cases stopsTransmitsEliminatesKeepsRecordsAndReports <;> decide

theorem art49_duty_undetermined_iff (networkOperatorFindsProhibitedInfo stopsTransmitsEliminatesKeepsRecordsAndReports : FactStatus) :
    (art49IllegalInfoHandling.expected networkOperatorFindsProhibitedInfo stopsTransmitsEliminatesKeepsRecordsAndReports).dutyApplies = .undetermined ↔
      networkOperatorFindsProhibitedInfo = .undetermined := by
  cases networkOperatorFindsProhibitedInfo <;> cases stopsTransmitsEliminatesKeepsRecordsAndReports <;> decide

theorem art49_violation_iff (networkOperatorFindsProhibitedInfo stopsTransmitsEliminatesKeepsRecordsAndReports : FactStatus) :
    (art49IllegalInfoHandling.expected networkOperatorFindsProhibitedInfo stopsTransmitsEliminatesKeepsRecordsAndReports).violated = .established ↔
      networkOperatorFindsProhibitedInfo = .established ∧ stopsTransmitsEliminatesKeepsRecordsAndReports = .negated := by
  cases networkOperatorFindsProhibitedInfo <;> cases stopsTransmitsEliminatesKeepsRecordsAndReports <;> decide

theorem art49_violation_negated_iff (networkOperatorFindsProhibitedInfo stopsTransmitsEliminatesKeepsRecordsAndReports : FactStatus) :
    (art49IllegalInfoHandling.expected networkOperatorFindsProhibitedInfo stopsTransmitsEliminatesKeepsRecordsAndReports).violated = .negated ↔
      networkOperatorFindsProhibitedInfo = .negated ∨ stopsTransmitsEliminatesKeepsRecordsAndReports = .established := by
  cases networkOperatorFindsProhibitedInfo <;> cases stopsTransmitsEliminatesKeepsRecordsAndReports <;> decide

theorem art49_violation_undetermined_iff (networkOperatorFindsProhibitedInfo stopsTransmitsEliminatesKeepsRecordsAndReports : FactStatus) :
    (art49IllegalInfoHandling.expected networkOperatorFindsProhibitedInfo stopsTransmitsEliminatesKeepsRecordsAndReports).violated = .undetermined ↔
      networkOperatorFindsProhibitedInfo ≠ .negated ∧ stopsTransmitsEliminatesKeepsRecordsAndReports ≠ .established ∧
        (networkOperatorFindsProhibitedInfo = .undetermined ∨ stopsTransmitsEliminatesKeepsRecordsAndReports = .undetermined) := by
  cases networkOperatorFindsProhibitedInfo <;> cases stopsTransmitsEliminatesKeepsRecordsAndReports <;> decide

theorem art49_boundaries :
    (art49IllegalInfoHandling.expected .established .negated).violated = .established ∧
    (art49IllegalInfoHandling.expected .established .established).violated = .negated ∧
    (art49IllegalInfoHandling.expected .negated .negated).violated = .negated ∧
    (art49IllegalInfoHandling.expected .established .negated).dutyApplies = .established := by
  decide

theorem art49_unknown_boundaries :
    (art49IllegalInfoHandling.expected .established .undetermined).violated = .undetermined ∧
    (art49IllegalInfoHandling.expected .undetermined .negated).violated = .undetermined ∧
    (art49IllegalInfoHandling.expected .undetermined .established).violated = .negated ∧
    (art49IllegalInfoHandling.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第50条第1款：发送的电子信息、提供的应用软件不得设置恶意程序，不得含有法律、行政法规禁止发布或者传输的信息。 -/
@[legal_model] def art50MaliciousCode :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_048", "2026-01-01", 50, "1"⟩,
       "任何个人和组织发送的电子信息、提供的应用软件，不得设置恶意程序，不得含有法律、行政法规禁止发布或者传输的信息。"⟩
     methods := [.literal]
     conclusion := "发送电子信息或者提供应用软件（`sendsElectronicInfoOrProvidesAppSoftware`）时，设置恶意程序或者含有法律、行政法规禁止发布或者传输的信息（`setsMaliciousProgramOrContainsProhibitedInfo`）均确认时，违反第50条第1款禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第50条第1款任何个人和组织发送的电子信息、提供的应用软件不得设置恶意程序、不得含有法律、行政法规禁止发布或者传输的信息的禁止。是否发送电子信息或者提供应用软件、是否设置恶意程序或者含有禁止发布或者传输的信息作为外部事实提供；第50条第2款电子信息发送服务提供者和应用软件下载服务提供者的安全管理义务不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "任何个人和组织发送电子信息或者提供应用软件",
       "设置恶意程序，或者含有法律、行政法规禁止发布或者传输的信息"
     ] },
   fun sendsElectronicInfoOrProvidesAppSoftware setsMaliciousProgramOrContainsProhibitedInfo =>
     sendsElectronicInfoOrProvidesAppSoftware.and setsMaliciousProgramOrContainsProhibitedInfo⟩

theorem art50_iff (sendsElectronicInfoOrProvidesAppSoftware setsMaliciousProgramOrContainsProhibitedInfo : FactStatus) :
    (art50MaliciousCode.expected sendsElectronicInfoOrProvidesAppSoftware setsMaliciousProgramOrContainsProhibitedInfo) = .established ↔
      sendsElectronicInfoOrProvidesAppSoftware = .established ∧ setsMaliciousProgramOrContainsProhibitedInfo = .established := by
  cases sendsElectronicInfoOrProvidesAppSoftware <;> cases setsMaliciousProgramOrContainsProhibitedInfo <;> decide

theorem art50_negated_iff (sendsElectronicInfoOrProvidesAppSoftware setsMaliciousProgramOrContainsProhibitedInfo : FactStatus) :
    (art50MaliciousCode.expected sendsElectronicInfoOrProvidesAppSoftware setsMaliciousProgramOrContainsProhibitedInfo) = .negated ↔
      sendsElectronicInfoOrProvidesAppSoftware = .negated ∨ setsMaliciousProgramOrContainsProhibitedInfo = .negated := by
  cases sendsElectronicInfoOrProvidesAppSoftware <;> cases setsMaliciousProgramOrContainsProhibitedInfo <;> decide

theorem art50_undetermined_iff (sendsElectronicInfoOrProvidesAppSoftware setsMaliciousProgramOrContainsProhibitedInfo : FactStatus) :
    (art50MaliciousCode.expected sendsElectronicInfoOrProvidesAppSoftware setsMaliciousProgramOrContainsProhibitedInfo) = .undetermined ↔
      sendsElectronicInfoOrProvidesAppSoftware ≠ .negated ∧ setsMaliciousProgramOrContainsProhibitedInfo ≠ .negated ∧ (sendsElectronicInfoOrProvidesAppSoftware = .undetermined ∨ setsMaliciousProgramOrContainsProhibitedInfo = .undetermined) := by
  cases sendsElectronicInfoOrProvidesAppSoftware <;> cases setsMaliciousProgramOrContainsProhibitedInfo <;> decide

theorem art50_boundaries :
    art50MaliciousCode.expected .established .established = .established ∧
    art50MaliciousCode.expected .established .negated = .negated ∧
    art50MaliciousCode.expected .negated .established = .negated ∧
    art50MaliciousCode.expected .negated .negated = .negated := by
  decide

theorem art50_unknown_boundaries :
    art50MaliciousCode.expected .established .undetermined = .undetermined ∧
    art50MaliciousCode.expected .undetermined .established = .undetermined ∧
    art50MaliciousCode.expected .negated .undetermined = .negated ∧
    art50MaliciousCode.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第50条第2款：电子信息发送服务提供者和应用软件下载服务提供者知道用户有前款规定行为时的处置、记录与报告义务与违反。 -/
@[legal_model] structure Art50ServiceProviderHandlingOutcome where
  /-- 知道用户有第50条第1款规定行为时的停止服务、消除、保存记录与报告义务成立。 -/
  dutyApplies : FactStatus
  /-- 知道用户有第50条第1款规定行为而未停止提供服务、消除处置、保存记录或者报告。 -/
  violated : FactStatus

@[legal_model] def art50ServiceProviderHandling :
    LegalModel (FactStatus → FactStatus → Art50ServiceProviderHandlingOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_048", "2026-01-01", 50, "2"⟩,
       "电子信息发送服务提供者和应用软件下载服务提供者，应当履行安全管理义务，知道其用户有前款规定行为的，应当停止提供服务，采取消除等处置措施，保存有关记录，并向有关主管部门报告。"⟩
     methods := [.literal]
     conclusion := "电子信息发送服务提供者或者应用软件下载服务提供者知道其用户有第50条第1款规定的行为（`providerKnowsUserViolation`）时，停止提供服务，采取消除等处置措施，保存有关记录，并向有关主管部门报告的义务（`dutyApplies`）成立；义务成立而未停止提供服务、未采取消除等处置措施、未保存有关记录或者未向有关主管部门报告（`stopsServiceEliminatesKeepsRecordsAndReports` 明确否定）时违反（`violated`）成立；义务成立而是否履行上述义务未定时未定。"
     scopeNote := "只核第50条第2款电子信息发送服务提供者和应用软件下载服务提供者知道其用户有前款规定行为时的停止服务、消除处置、保存记录与报告义务。是否属于电子信息发送服务提供者或者应用软件下载服务提供者、是否知道其用户有第50条第1款规定的行为、是否履行上述义务作为外部事实提供；“知道”的认定标准与安全管理义务的一般要求不在本模型展开；第50条第1款的禁止另行建模；法律责任条款不在本模型展开。"
     externalFacts := [
       "电子信息发送服务提供者或者应用软件下载服务提供者知道其用户有第50条第1款规定的行为",
       "停止提供服务，采取消除等处置措施，保存有关记录，并向有关主管部门报告"
     ] },
   fun providerKnowsUserViolation stopsServiceEliminatesKeepsRecordsAndReports =>
     { dutyApplies := providerKnowsUserViolation
       violated := providerKnowsUserViolation.and stopsServiceEliminatesKeepsRecordsAndReports.not }⟩

theorem art50_provider_duty_iff (providerKnowsUserViolation stopsServiceEliminatesKeepsRecordsAndReports : FactStatus) :
    (art50ServiceProviderHandling.expected providerKnowsUserViolation stopsServiceEliminatesKeepsRecordsAndReports).dutyApplies = .established ↔
      providerKnowsUserViolation = .established := by
  cases providerKnowsUserViolation <;> cases stopsServiceEliminatesKeepsRecordsAndReports <;> decide

theorem art50_provider_duty_negated_iff (providerKnowsUserViolation stopsServiceEliminatesKeepsRecordsAndReports : FactStatus) :
    (art50ServiceProviderHandling.expected providerKnowsUserViolation stopsServiceEliminatesKeepsRecordsAndReports).dutyApplies = .negated ↔
      providerKnowsUserViolation = .negated := by
  cases providerKnowsUserViolation <;> cases stopsServiceEliminatesKeepsRecordsAndReports <;> decide

theorem art50_provider_duty_undetermined_iff (providerKnowsUserViolation stopsServiceEliminatesKeepsRecordsAndReports : FactStatus) :
    (art50ServiceProviderHandling.expected providerKnowsUserViolation stopsServiceEliminatesKeepsRecordsAndReports).dutyApplies = .undetermined ↔
      providerKnowsUserViolation = .undetermined := by
  cases providerKnowsUserViolation <;> cases stopsServiceEliminatesKeepsRecordsAndReports <;> decide

theorem art50_provider_violation_iff (providerKnowsUserViolation stopsServiceEliminatesKeepsRecordsAndReports : FactStatus) :
    (art50ServiceProviderHandling.expected providerKnowsUserViolation stopsServiceEliminatesKeepsRecordsAndReports).violated = .established ↔
      providerKnowsUserViolation = .established ∧ stopsServiceEliminatesKeepsRecordsAndReports = .negated := by
  cases providerKnowsUserViolation <;> cases stopsServiceEliminatesKeepsRecordsAndReports <;> decide

theorem art50_provider_violation_negated_iff (providerKnowsUserViolation stopsServiceEliminatesKeepsRecordsAndReports : FactStatus) :
    (art50ServiceProviderHandling.expected providerKnowsUserViolation stopsServiceEliminatesKeepsRecordsAndReports).violated = .negated ↔
      providerKnowsUserViolation = .negated ∨ stopsServiceEliminatesKeepsRecordsAndReports = .established := by
  cases providerKnowsUserViolation <;> cases stopsServiceEliminatesKeepsRecordsAndReports <;> decide

theorem art50_provider_violation_undetermined_iff (providerKnowsUserViolation stopsServiceEliminatesKeepsRecordsAndReports : FactStatus) :
    (art50ServiceProviderHandling.expected providerKnowsUserViolation stopsServiceEliminatesKeepsRecordsAndReports).violated = .undetermined ↔
      providerKnowsUserViolation ≠ .negated ∧ stopsServiceEliminatesKeepsRecordsAndReports ≠ .established ∧
        (providerKnowsUserViolation = .undetermined ∨ stopsServiceEliminatesKeepsRecordsAndReports = .undetermined) := by
  cases providerKnowsUserViolation <;> cases stopsServiceEliminatesKeepsRecordsAndReports <;> decide

theorem art50_provider_boundaries :
    (art50ServiceProviderHandling.expected .established .negated).violated = .established ∧
    (art50ServiceProviderHandling.expected .established .established).violated = .negated ∧
    (art50ServiceProviderHandling.expected .negated .negated).violated = .negated ∧
    (art50ServiceProviderHandling.expected .established .negated).dutyApplies = .established := by
  decide

theorem art50_provider_unknown_boundaries :
    (art50ServiceProviderHandling.expected .established .undetermined).violated = .undetermined ∧
    (art50ServiceProviderHandling.expected .undetermined .negated).violated = .undetermined ∧
    (art50ServiceProviderHandling.expected .undetermined .established).violated = .negated ∧
    (art50ServiceProviderHandling.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第51条第1款：建立网络信息安全投诉、举报制度，公布受理方式并及时受理处理的义务与违反。 -/
@[legal_model] structure Art51ComplaintSystemOutcome where
  /-- 建立网络信息安全投诉、举报制度并公布方式及时受理处理的义务成立。 -/
  dutyApplies : FactStatus
  /-- 未建立投诉举报制度、未公布投诉举报方式或者未及时受理并处理投诉举报。 -/
  violated : FactStatus

@[legal_model] def art51ComplaintSystem :
    LegalModel (FactStatus → FactStatus → Art51ComplaintSystemOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_048", "2026-01-01", 51, "1"⟩,
       "网络运营者应当建立网络信息安全投诉、举报制度，公布投诉、举报方式等信息，及时受理并处理有关网络信息安全的投诉和举报。"⟩
     methods := [.literal]
     conclusion := "网络运营者（`networkOperator`）时，建立网络信息安全投诉、举报制度，公布投诉、举报方式等信息，及时受理并处理有关网络信息安全的投诉和举报的义务（`dutyApplies`）成立；义务成立而未建立制度、未公布投诉举报方式或者未及时受理并处理（`establishesComplaintSystemPublishesChannelsTimelyHandles` 明确否定）时违反（`violated`）成立；义务成立而是否建立制度、公布方式并受理处理未定时未定。"
     scopeNote := "只核第51条第1款网络运营者建立网络信息安全投诉、举报制度，公布投诉、举报方式等信息，及时受理并处理有关投诉、举报的义务。网络运营者资格、是否建立制度并公布方式、是否及时受理并处理作为外部事实提供；投诉处理时限与程序不在本模型展开；第51条第2款配合监督检查的义务不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "网络运营者",
       "建立网络信息安全投诉、举报制度，公布投诉、举报方式等信息，及时受理并处理有关网络信息安全的投诉和举报"
     ] },
   fun networkOperator establishesComplaintSystemPublishesChannelsTimelyHandles =>
     { dutyApplies := networkOperator
       violated := networkOperator.and establishesComplaintSystemPublishesChannelsTimelyHandles.not }⟩

theorem art51_duty_iff (networkOperator establishesComplaintSystemPublishesChannelsTimelyHandles : FactStatus) :
    (art51ComplaintSystem.expected networkOperator establishesComplaintSystemPublishesChannelsTimelyHandles).dutyApplies = .established ↔
      networkOperator = .established := by
  cases networkOperator <;> cases establishesComplaintSystemPublishesChannelsTimelyHandles <;> decide

theorem art51_duty_negated_iff (networkOperator establishesComplaintSystemPublishesChannelsTimelyHandles : FactStatus) :
    (art51ComplaintSystem.expected networkOperator establishesComplaintSystemPublishesChannelsTimelyHandles).dutyApplies = .negated ↔
      networkOperator = .negated := by
  cases networkOperator <;> cases establishesComplaintSystemPublishesChannelsTimelyHandles <;> decide

theorem art51_duty_undetermined_iff (networkOperator establishesComplaintSystemPublishesChannelsTimelyHandles : FactStatus) :
    (art51ComplaintSystem.expected networkOperator establishesComplaintSystemPublishesChannelsTimelyHandles).dutyApplies = .undetermined ↔
      networkOperator = .undetermined := by
  cases networkOperator <;> cases establishesComplaintSystemPublishesChannelsTimelyHandles <;> decide

theorem art51_violation_iff (networkOperator establishesComplaintSystemPublishesChannelsTimelyHandles : FactStatus) :
    (art51ComplaintSystem.expected networkOperator establishesComplaintSystemPublishesChannelsTimelyHandles).violated = .established ↔
      networkOperator = .established ∧ establishesComplaintSystemPublishesChannelsTimelyHandles = .negated := by
  cases networkOperator <;> cases establishesComplaintSystemPublishesChannelsTimelyHandles <;> decide

theorem art51_violation_negated_iff (networkOperator establishesComplaintSystemPublishesChannelsTimelyHandles : FactStatus) :
    (art51ComplaintSystem.expected networkOperator establishesComplaintSystemPublishesChannelsTimelyHandles).violated = .negated ↔
      networkOperator = .negated ∨ establishesComplaintSystemPublishesChannelsTimelyHandles = .established := by
  cases networkOperator <;> cases establishesComplaintSystemPublishesChannelsTimelyHandles <;> decide

theorem art51_violation_undetermined_iff (networkOperator establishesComplaintSystemPublishesChannelsTimelyHandles : FactStatus) :
    (art51ComplaintSystem.expected networkOperator establishesComplaintSystemPublishesChannelsTimelyHandles).violated = .undetermined ↔
      networkOperator ≠ .negated ∧ establishesComplaintSystemPublishesChannelsTimelyHandles ≠ .established ∧
        (networkOperator = .undetermined ∨ establishesComplaintSystemPublishesChannelsTimelyHandles = .undetermined) := by
  cases networkOperator <;> cases establishesComplaintSystemPublishesChannelsTimelyHandles <;> decide

theorem art51_boundaries :
    (art51ComplaintSystem.expected .established .negated).violated = .established ∧
    (art51ComplaintSystem.expected .established .established).violated = .negated ∧
    (art51ComplaintSystem.expected .negated .negated).violated = .negated ∧
    (art51ComplaintSystem.expected .established .negated).dutyApplies = .established := by
  decide

theorem art51_unknown_boundaries :
    (art51ComplaintSystem.expected .established .undetermined).violated = .undetermined ∧
    (art51ComplaintSystem.expected .undetermined .negated).violated = .undetermined ∧
    (art51ComplaintSystem.expected .undetermined .established).violated = .negated ∧
    (art51ComplaintSystem.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第51条第2款：网络运营者对网信部门和有关部门依法实施的监督检查予以配合的义务与违反。 -/
@[legal_model] structure Art51SupervisionCooperationOutcome where
  /-- 对依法实施的监督检查予以配合的义务成立。 -/
  dutyApplies : FactStatus
  /-- 对网信部门和有关部门依法实施的监督检查未予配合。 -/
  violated : FactStatus

@[legal_model] def art51SupervisionCooperation :
    LegalModel (FactStatus → FactStatus → Art51SupervisionCooperationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_048", "2026-01-01", 51, "2"⟩,
       "网络运营者对网信部门和有关部门依法实施的监督检查，应当予以配合。"⟩
     methods := [.literal]
     conclusion := "网信部门和有关部门依法对网络运营者实施监督检查（`supervisionInspectionConducted`）时，网络运营者予以配合的义务（`dutyApplies`）成立；义务成立而未予以配合（`cooperatesWithSupervisionInspection` 明确否定）时违反（`violated`）成立；义务成立而是否配合未定时未定。"
     scopeNote := "只核第51条第2款网络运营者对网信部门和有关部门依法实施的监督检查予以配合的义务。是否依法实施监督检查、网络运营者是否予以配合作为外部事实提供；监督检查的权限、程序以及拒绝、阻碍监督检查的法律责任不在本模型展开；第51条第1款投诉举报制度不在本模型展开。"
     externalFacts := [
       "网信部门和有关部门依法对网络运营者实施监督检查",
       "网络运营者予以配合"
     ] },
   fun supervisionInspectionConducted cooperatesWithSupervisionInspection =>
     { dutyApplies := supervisionInspectionConducted
       violated := supervisionInspectionConducted.and cooperatesWithSupervisionInspection.not }⟩

theorem art51_cooperation_duty_iff (supervisionInspectionConducted cooperatesWithSupervisionInspection : FactStatus) :
    (art51SupervisionCooperation.expected supervisionInspectionConducted cooperatesWithSupervisionInspection).dutyApplies = .established ↔
      supervisionInspectionConducted = .established := by
  cases supervisionInspectionConducted <;> cases cooperatesWithSupervisionInspection <;> decide

theorem art51_cooperation_duty_negated_iff (supervisionInspectionConducted cooperatesWithSupervisionInspection : FactStatus) :
    (art51SupervisionCooperation.expected supervisionInspectionConducted cooperatesWithSupervisionInspection).dutyApplies = .negated ↔
      supervisionInspectionConducted = .negated := by
  cases supervisionInspectionConducted <;> cases cooperatesWithSupervisionInspection <;> decide

theorem art51_cooperation_duty_undetermined_iff (supervisionInspectionConducted cooperatesWithSupervisionInspection : FactStatus) :
    (art51SupervisionCooperation.expected supervisionInspectionConducted cooperatesWithSupervisionInspection).dutyApplies = .undetermined ↔
      supervisionInspectionConducted = .undetermined := by
  cases supervisionInspectionConducted <;> cases cooperatesWithSupervisionInspection <;> decide

theorem art51_cooperation_violation_iff (supervisionInspectionConducted cooperatesWithSupervisionInspection : FactStatus) :
    (art51SupervisionCooperation.expected supervisionInspectionConducted cooperatesWithSupervisionInspection).violated = .established ↔
      supervisionInspectionConducted = .established ∧ cooperatesWithSupervisionInspection = .negated := by
  cases supervisionInspectionConducted <;> cases cooperatesWithSupervisionInspection <;> decide

theorem art51_cooperation_violation_negated_iff (supervisionInspectionConducted cooperatesWithSupervisionInspection : FactStatus) :
    (art51SupervisionCooperation.expected supervisionInspectionConducted cooperatesWithSupervisionInspection).violated = .negated ↔
      supervisionInspectionConducted = .negated ∨ cooperatesWithSupervisionInspection = .established := by
  cases supervisionInspectionConducted <;> cases cooperatesWithSupervisionInspection <;> decide

theorem art51_cooperation_violation_undetermined_iff (supervisionInspectionConducted cooperatesWithSupervisionInspection : FactStatus) :
    (art51SupervisionCooperation.expected supervisionInspectionConducted cooperatesWithSupervisionInspection).violated = .undetermined ↔
      supervisionInspectionConducted ≠ .negated ∧ cooperatesWithSupervisionInspection ≠ .established ∧
        (supervisionInspectionConducted = .undetermined ∨ cooperatesWithSupervisionInspection = .undetermined) := by
  cases supervisionInspectionConducted <;> cases cooperatesWithSupervisionInspection <;> decide

theorem art51_cooperation_boundaries :
    (art51SupervisionCooperation.expected .established .negated).violated = .established ∧
    (art51SupervisionCooperation.expected .established .established).violated = .negated ∧
    (art51SupervisionCooperation.expected .negated .negated).violated = .negated ∧
    (art51SupervisionCooperation.expected .established .negated).dutyApplies = .established := by
  decide

theorem art51_cooperation_unknown_boundaries :
    (art51SupervisionCooperation.expected .established .undetermined).violated = .undetermined ∧
    (art51SupervisionCooperation.expected .undetermined .negated).violated = .undetermined ∧
    (art51SupervisionCooperation.expected .undetermined .established).violated = .negated ∧
    (art51SupervisionCooperation.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第52条：国家网信部门和有关部门发现法律、行政法规禁止发布或者传输的信息时要求停止传输、消除并保存记录的义务与违反。 -/
@[legal_model] structure Art52DomesticProhibitedInfoOutcome where
  /-- 发现禁止发布或者传输信息时要求停止传输、消除并保存记录的义务成立。 -/
  dutyApplies : FactStatus
  /-- 发现禁止发布或者传输的信息而未要求停止传输、消除处置或者保存记录。 -/
  violated : FactStatus

@[legal_model] def art52DomesticProhibitedInfo :
    LegalModel (FactStatus → FactStatus → Art52DomesticProhibitedInfoOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_048", "2026-01-01", 52, "1"⟩,
       "国家网信部门和有关部门依法履行网络信息安全监督管理职责，发现法律、行政法规禁止发布或者传输的信息的，应当要求网络运营者停止传输，采取消除等处置措施，保存有关记录；对来源于中华人民共和国境外的上述信息，应当通知有关机构采取技术措施和其他必要措施阻断传播。"⟩
     methods := [.literal]
     conclusion := "国家网信部门和有关部门发现法律、行政法规禁止发布或者传输的信息（`authorityFindsProhibitedInfo`）时，要求网络运营者停止传输，采取消除等处置措施，保存有关记录的义务（`dutyApplies`）成立；义务成立而未要求停止传输、消除处置或者保存记录（`requiresStopTransmissionEliminationAndRecords` 明确否定）时违反（`violated`）成立；义务成立而是否要求停止传输、消除并保存记录未定时未定。"
     scopeNote := "只核第52条国家网信部门和有关部门发现法律、行政法规禁止发布或者传输的信息时要求网络运营者停止传输、采取消除等处置措施、保存有关记录的义务。是否发现禁止发布或者传输的信息、是否要求网络运营者采取上述措施作为外部事实提供；对来源于中华人民共和国境外的上述信息通知有关机构阻断传播不在本模型展开；部门职权依据与法律责任条款不在本模型展开。"
     externalFacts := [
       "国家网信部门和有关部门发现法律、行政法规禁止发布或者传输的信息",
       "要求网络运营者停止传输，采取消除等处置措施，保存有关记录"
     ] },
   fun authorityFindsProhibitedInfo requiresStopTransmissionEliminationAndRecords =>
     { dutyApplies := authorityFindsProhibitedInfo
       violated := authorityFindsProhibitedInfo.and requiresStopTransmissionEliminationAndRecords.not }⟩

theorem art52_duty_iff (authorityFindsProhibitedInfo requiresStopTransmissionEliminationAndRecords : FactStatus) :
    (art52DomesticProhibitedInfo.expected authorityFindsProhibitedInfo requiresStopTransmissionEliminationAndRecords).dutyApplies = .established ↔
      authorityFindsProhibitedInfo = .established := by
  cases authorityFindsProhibitedInfo <;> cases requiresStopTransmissionEliminationAndRecords <;> decide

theorem art52_duty_negated_iff (authorityFindsProhibitedInfo requiresStopTransmissionEliminationAndRecords : FactStatus) :
    (art52DomesticProhibitedInfo.expected authorityFindsProhibitedInfo requiresStopTransmissionEliminationAndRecords).dutyApplies = .negated ↔
      authorityFindsProhibitedInfo = .negated := by
  cases authorityFindsProhibitedInfo <;> cases requiresStopTransmissionEliminationAndRecords <;> decide

theorem art52_duty_undetermined_iff (authorityFindsProhibitedInfo requiresStopTransmissionEliminationAndRecords : FactStatus) :
    (art52DomesticProhibitedInfo.expected authorityFindsProhibitedInfo requiresStopTransmissionEliminationAndRecords).dutyApplies = .undetermined ↔
      authorityFindsProhibitedInfo = .undetermined := by
  cases authorityFindsProhibitedInfo <;> cases requiresStopTransmissionEliminationAndRecords <;> decide

theorem art52_violation_iff (authorityFindsProhibitedInfo requiresStopTransmissionEliminationAndRecords : FactStatus) :
    (art52DomesticProhibitedInfo.expected authorityFindsProhibitedInfo requiresStopTransmissionEliminationAndRecords).violated = .established ↔
      authorityFindsProhibitedInfo = .established ∧ requiresStopTransmissionEliminationAndRecords = .negated := by
  cases authorityFindsProhibitedInfo <;> cases requiresStopTransmissionEliminationAndRecords <;> decide

theorem art52_violation_negated_iff (authorityFindsProhibitedInfo requiresStopTransmissionEliminationAndRecords : FactStatus) :
    (art52DomesticProhibitedInfo.expected authorityFindsProhibitedInfo requiresStopTransmissionEliminationAndRecords).violated = .negated ↔
      authorityFindsProhibitedInfo = .negated ∨ requiresStopTransmissionEliminationAndRecords = .established := by
  cases authorityFindsProhibitedInfo <;> cases requiresStopTransmissionEliminationAndRecords <;> decide

theorem art52_violation_undetermined_iff (authorityFindsProhibitedInfo requiresStopTransmissionEliminationAndRecords : FactStatus) :
    (art52DomesticProhibitedInfo.expected authorityFindsProhibitedInfo requiresStopTransmissionEliminationAndRecords).violated = .undetermined ↔
      authorityFindsProhibitedInfo ≠ .negated ∧ requiresStopTransmissionEliminationAndRecords ≠ .established ∧
        (authorityFindsProhibitedInfo = .undetermined ∨ requiresStopTransmissionEliminationAndRecords = .undetermined) := by
  cases authorityFindsProhibitedInfo <;> cases requiresStopTransmissionEliminationAndRecords <;> decide

theorem art52_boundaries :
    (art52DomesticProhibitedInfo.expected .established .negated).violated = .established ∧
    (art52DomesticProhibitedInfo.expected .established .established).violated = .negated ∧
    (art52DomesticProhibitedInfo.expected .negated .negated).violated = .negated ∧
    (art52DomesticProhibitedInfo.expected .established .negated).dutyApplies = .established := by
  decide

theorem art52_unknown_boundaries :
    (art52DomesticProhibitedInfo.expected .established .undetermined).violated = .undetermined ∧
    (art52DomesticProhibitedInfo.expected .undetermined .negated).violated = .undetermined ∧
    (art52DomesticProhibitedInfo.expected .undetermined .established).violated = .negated ∧
    (art52DomesticProhibitedInfo.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第52条：对来源于境外的法律、行政法规禁止发布或者传输的信息通知有关机构阻断传播的义务与违反。 -/
@[legal_model] structure Art52OverseasProhibitedInfoOutcome where
  /-- 对境外来源禁止信息通知有关机构阻断传播的义务成立。 -/
  dutyApplies : FactStatus
  /-- 对境外来源的禁止发布或者传输信息未通知有关机构阻断传播。 -/
  violated : FactStatus

@[legal_model] def art52OverseasProhibitedInfo :
    LegalModel (FactStatus → FactStatus → Art52OverseasProhibitedInfoOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_048", "2026-01-01", 52, "1"⟩,
       "国家网信部门和有关部门依法履行网络信息安全监督管理职责，发现法律、行政法规禁止发布或者传输的信息的，应当要求网络运营者停止传输，采取消除等处置措施，保存有关记录；对来源于中华人民共和国境外的上述信息，应当通知有关机构采取技术措施和其他必要措施阻断传播。"⟩
     methods := [.literal]
     conclusion := "法律、行政法规禁止发布或者传输的信息来源于中华人民共和国境外（`prohibitedInfoOriginatesOverseas`）时，通知有关机构采取技术措施和其他必要措施阻断传播的义务（`dutyApplies`）成立；义务成立而未通知有关机构采取技术措施和其他必要措施阻断传播（`notifiesAgenciesToBlockDissemination` 明确否定）时违反（`violated`）成立；义务成立而是否通知阻断未定时未定。"
     scopeNote := "只核第52条对来源于中华人民共和国境外的法律、行政法规禁止发布或者传输的信息通知有关机构采取技术措施和其他必要措施阻断传播的义务。信息来源是否在境外、是否通知有关机构并采取阻断措施作为外部事实提供；境内信息的停止传输、消除与记录义务不在本模型展开；技术措施的具体方式与部门职权依据不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "法律、行政法规禁止发布或者传输的信息来源于中华人民共和国境外",
       "通知有关机构采取技术措施和其他必要措施阻断传播"
     ] },
   fun prohibitedInfoOriginatesOverseas notifiesAgenciesToBlockDissemination =>
     { dutyApplies := prohibitedInfoOriginatesOverseas
       violated := prohibitedInfoOriginatesOverseas.and notifiesAgenciesToBlockDissemination.not }⟩

theorem art52_overseas_duty_iff (prohibitedInfoOriginatesOverseas notifiesAgenciesToBlockDissemination : FactStatus) :
    (art52OverseasProhibitedInfo.expected prohibitedInfoOriginatesOverseas notifiesAgenciesToBlockDissemination).dutyApplies = .established ↔
      prohibitedInfoOriginatesOverseas = .established := by
  cases prohibitedInfoOriginatesOverseas <;> cases notifiesAgenciesToBlockDissemination <;> decide

theorem art52_overseas_duty_negated_iff (prohibitedInfoOriginatesOverseas notifiesAgenciesToBlockDissemination : FactStatus) :
    (art52OverseasProhibitedInfo.expected prohibitedInfoOriginatesOverseas notifiesAgenciesToBlockDissemination).dutyApplies = .negated ↔
      prohibitedInfoOriginatesOverseas = .negated := by
  cases prohibitedInfoOriginatesOverseas <;> cases notifiesAgenciesToBlockDissemination <;> decide

theorem art52_overseas_duty_undetermined_iff (prohibitedInfoOriginatesOverseas notifiesAgenciesToBlockDissemination : FactStatus) :
    (art52OverseasProhibitedInfo.expected prohibitedInfoOriginatesOverseas notifiesAgenciesToBlockDissemination).dutyApplies = .undetermined ↔
      prohibitedInfoOriginatesOverseas = .undetermined := by
  cases prohibitedInfoOriginatesOverseas <;> cases notifiesAgenciesToBlockDissemination <;> decide

theorem art52_overseas_violation_iff (prohibitedInfoOriginatesOverseas notifiesAgenciesToBlockDissemination : FactStatus) :
    (art52OverseasProhibitedInfo.expected prohibitedInfoOriginatesOverseas notifiesAgenciesToBlockDissemination).violated = .established ↔
      prohibitedInfoOriginatesOverseas = .established ∧ notifiesAgenciesToBlockDissemination = .negated := by
  cases prohibitedInfoOriginatesOverseas <;> cases notifiesAgenciesToBlockDissemination <;> decide

theorem art52_overseas_violation_negated_iff (prohibitedInfoOriginatesOverseas notifiesAgenciesToBlockDissemination : FactStatus) :
    (art52OverseasProhibitedInfo.expected prohibitedInfoOriginatesOverseas notifiesAgenciesToBlockDissemination).violated = .negated ↔
      prohibitedInfoOriginatesOverseas = .negated ∨ notifiesAgenciesToBlockDissemination = .established := by
  cases prohibitedInfoOriginatesOverseas <;> cases notifiesAgenciesToBlockDissemination <;> decide

theorem art52_overseas_violation_undetermined_iff (prohibitedInfoOriginatesOverseas notifiesAgenciesToBlockDissemination : FactStatus) :
    (art52OverseasProhibitedInfo.expected prohibitedInfoOriginatesOverseas notifiesAgenciesToBlockDissemination).violated = .undetermined ↔
      prohibitedInfoOriginatesOverseas ≠ .negated ∧ notifiesAgenciesToBlockDissemination ≠ .established ∧
        (prohibitedInfoOriginatesOverseas = .undetermined ∨ notifiesAgenciesToBlockDissemination = .undetermined) := by
  cases prohibitedInfoOriginatesOverseas <;> cases notifiesAgenciesToBlockDissemination <;> decide

theorem art52_overseas_boundaries :
    (art52OverseasProhibitedInfo.expected .established .negated).violated = .established ∧
    (art52OverseasProhibitedInfo.expected .established .established).violated = .negated ∧
    (art52OverseasProhibitedInfo.expected .negated .negated).violated = .negated ∧
    (art52OverseasProhibitedInfo.expected .established .negated).dutyApplies = .established := by
  decide

theorem art52_overseas_unknown_boundaries :
    (art52OverseasProhibitedInfo.expected .established .undetermined).violated = .undetermined ∧
    (art52OverseasProhibitedInfo.expected .undetermined .negated).violated = .undetermined ∧
    (art52OverseasProhibitedInfo.expected .undetermined .established).violated = .negated ∧
    (art52OverseasProhibitedInfo.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

end CnLaw.Semantics.Cybersecurity.InformationSecurity
