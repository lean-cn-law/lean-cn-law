import CnLaw.Kernel.LegalModel.Attributes

/-!
# 反洗钱法：客户尽职调查禁止、交易报告与特别预防措施

《中华人民共和国反洗钱法》（`cn_05_039`，2025-01-01 施行）第28条、第31条、第35条、第38条、
第39条、第40条、第41条的语义模型。每个模型只覆盖条文的一个义务或违反结构，
三态取值采用强 Kleene 逻辑；具体边界由定理逐格锁定。
-/

namespace CnLaw.Semantics.Economic.AntiMoneyLaundering.ObligationsAndMeasures

open CnLaw CnLaw.Organization

/-- 第39条第1款异议处理期限的数值摘录（单位：日），与模型取值一并由定理锁定。 -/
@[legal_auxiliary "第39条第1款异议处理期限的数值摘录（单位：日）"] def art39ReplyDays : Nat := 15

/-! ## 第28条：不得为身份不明的客户提供服务或者与其进行交易 -/

/-- 第28条第2款第一句：不得为身份不明的客户提供服务或者与其进行交易。 -/
@[legal_model] def art28ServiceProhibition :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 28, "2"⟩,
       "金融机构不得为身份不明的客户提供服务或者与其进行交易，不得为客户开立匿名账户或者假名账户，不得为冒用他人身份的客户开立账户。"⟩
     methods := [.literal]
     conclusion := "为身份不明的客户提供服务或者与其进行交易（`providesService`）且客户身份不明（`identityUnknown`）均确认时违反成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第28条第2款第一句的禁止性规定。客户身份是否已按本法规定识别、是否属于采取合理措施仍不能确认身份的情形，以及金融机构是否实际提供服务或者与其交易，均作为外部事实提供。第1款建立客户尽职调查制度的义务、匿名账户与假名账户开户禁止及冒用他人身份开户禁止，见相邻模型。"
     externalFacts := [
       "金融机构为身份不明的客户提供服务或者与其进行交易的事实",
       "客户身份是否明确（是否按照本法规定识别，是否属于采取合理措施仍不能确认身份）"
     ] },
   fun providesService identityUnknown =>
     providesService.and identityUnknown⟩

theorem art28_service_iff (providesService identityUnknown : FactStatus) :
    art28ServiceProhibition.expected providesService identityUnknown = .established ↔
      providesService = .established ∧ identityUnknown = .established := by
  cases providesService <;> cases identityUnknown <;> decide

theorem art28_service_negated_iff (providesService identityUnknown : FactStatus) :
    art28ServiceProhibition.expected providesService identityUnknown = .negated ↔
      providesService = .negated ∨ identityUnknown = .negated := by
  cases providesService <;> cases identityUnknown <;> decide

theorem art28_service_undetermined_iff (providesService identityUnknown : FactStatus) :
    art28ServiceProhibition.expected providesService identityUnknown = .undetermined ↔
      providesService ≠ .negated ∧ identityUnknown ≠ .negated ∧
        (providesService = .undetermined ∨ identityUnknown = .undetermined) := by
  cases providesService <;> cases identityUnknown <;> decide

theorem art28_service_boundaries :
    art28ServiceProhibition.expected .established .established = .established ∧
    art28ServiceProhibition.expected .established .negated = .negated ∧
    art28ServiceProhibition.expected .negated .established = .negated ∧
    art28ServiceProhibition.expected .negated .negated = .negated := by
  decide

theorem art28_service_unknown_boundaries :
    art28ServiceProhibition.expected .established .undetermined = .undetermined ∧
    art28ServiceProhibition.expected .undetermined .established = .undetermined ∧
    art28ServiceProhibition.expected .negated .undetermined = .negated ∧
    art28ServiceProhibition.expected .undetermined .undetermined = .undetermined := by
  decide

/-! ## 第28条：不得为客户开立匿名账户或者假名账户，不得为冒用他人身份的客户开立账户 -/

/-- 第28条第2款第二、三句：不得为客户开立匿名账户或者假名账户，不得为冒用他人身份的客户开立账户。 -/
@[legal_model] def art28AccountProhibition :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 28, "2"⟩,
       "金融机构不得为身份不明的客户提供服务或者与其进行交易，不得为客户开立匿名账户或者假名账户，不得为冒用他人身份的客户开立账户。"⟩
     methods := [.literal]
     conclusion := "为客户开立账户（`opensAccount`）确认，且匿名、假名账户（`anonymousOrPseudonymous`）与冒用他人身份（`impersonatedIdentity`）任一确认时，违反第28条第2款开户禁止成立；开户被明确否定，或者匿名假名与冒用身份均明确否定时违反否定；开户确认而两项均未核实时未定。"
     scopeNote := "只核第28条第2款第二、三句的开户禁止。账户是否属于匿名账户或者假名账户、客户是否冒用他人身份以及开户事实，均作为外部事实提供。冒用他人身份的认定与责任不在本模型展开。"
     externalFacts := [
       "金融机构为客户开立账户的事实",
       "所开立账户属于匿名账户或者假名账户的事实",
       "客户冒用他人身份开户的事实"
     ] },
   fun opensAccount anonymousOrPseudonymous impersonatedIdentity =>
     opensAccount.and (anonymousOrPseudonymous.or impersonatedIdentity)⟩

theorem art28_account_iff (opensAccount anonymousOrPseudonymous impersonatedIdentity : FactStatus) :
    art28AccountProhibition.expected opensAccount anonymousOrPseudonymous impersonatedIdentity = .established ↔
      opensAccount = .established ∧ (anonymousOrPseudonymous = .established ∨ impersonatedIdentity = .established) := by
  cases opensAccount <;> cases anonymousOrPseudonymous <;> cases impersonatedIdentity <;> decide

theorem art28_account_negated_iff (opensAccount anonymousOrPseudonymous impersonatedIdentity : FactStatus) :
    art28AccountProhibition.expected opensAccount anonymousOrPseudonymous impersonatedIdentity = .negated ↔
      opensAccount = .negated ∨ (anonymousOrPseudonymous = .negated ∧ impersonatedIdentity = .negated) := by
  cases opensAccount <;> cases anonymousOrPseudonymous <;> cases impersonatedIdentity <;> decide

theorem art28_account_undetermined_iff (opensAccount anonymousOrPseudonymous impersonatedIdentity : FactStatus) :
    art28AccountProhibition.expected opensAccount anonymousOrPseudonymous impersonatedIdentity = .undetermined ↔
      opensAccount ≠ .negated ∧ ¬(anonymousOrPseudonymous = .negated ∧ impersonatedIdentity = .negated) ∧
        ¬(opensAccount = .established ∧ (anonymousOrPseudonymous = .established ∨ impersonatedIdentity = .established)) := by
  cases opensAccount <;> cases anonymousOrPseudonymous <;> cases impersonatedIdentity <;> decide

theorem art28_account_boundaries :
    art28AccountProhibition.expected .established .established .negated = .established ∧
    art28AccountProhibition.expected .established .negated .negated = .negated ∧
    art28AccountProhibition.expected .negated .established .established = .negated ∧
    art28AccountProhibition.expected .established .undetermined .negated = .undetermined := by
  decide

theorem art28_account_unknown_boundaries :
    art28AccountProhibition.expected .established .undetermined .negated = .undetermined ∧
    art28AccountProhibition.expected .undetermined .negated .negated = .negated ∧
    art28AccountProhibition.expected .undetermined .established .negated = .undetermined ∧
    art28AccountProhibition.expected .negated .undetermined .undetermined = .negated := by
  decide

/-! ## 第31条：核实代理关系、识别并核实代理人身份的义务成立，以及未履行的违反成立 -/

/-- 第31条第1款的两项结论：核实代理关系、识别并核实代理人身份的义务成立，以及未履行的违反成立。 -/
@[legal_model] structure Art31AgencyOutcome where
  /-- 核实代理关系、识别并核实代理人身份的义务成立。 -/
  dutyApplies : FactStatus
  /-- 未按照规定核实代理关系，识别并核实代理人的身份。 -/
  violated : FactStatus

@[legal_model] def art31Agency :
    LegalModel (FactStatus → FactStatus → Art31AgencyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 31, "1"⟩,
       "客户由他人代理办理业务的，金融机构应当按照规定核实代理关系，识别并核实代理人的身份。"⟩
     methods := [.literal]
     conclusion := "客户由他人代理办理业务（`agentHandled`）时核实代理关系并识别、核实代理人身份的义务成立；代理业务确认而未依规核实时违反成立。"
     scopeNote := "只核第31条第1款：代理业务确认即义务触发；核实义务被明确否定即违反成立；代理业务确认而核实与否未定时未定，不推定为已核实。代理关系是否成立、代理人身份资料是否真实由外部事实提供。“按照规定”所指具体程序不在本模型展开。"
     externalFacts := [
       "客户由他人代理办理业务的事实",
       "金融机构按照规定核实代理关系、识别并核实代理人身份的事实"
     ] },
   fun agentHandled agencyVerified =>
     { dutyApplies := agentHandled
       violated := agentHandled.and agencyVerified.not }⟩

theorem art31_agency_duty_iff (agentHandled agencyVerified : FactStatus) :
    (art31Agency.expected agentHandled agencyVerified).dutyApplies = .established ↔
      agentHandled = .established := by
  cases agentHandled <;> cases agencyVerified <;> decide

theorem art31_agency_duty_negated_iff (agentHandled agencyVerified : FactStatus) :
    (art31Agency.expected agentHandled agencyVerified).dutyApplies = .negated ↔
      agentHandled = .negated := by
  cases agentHandled <;> cases agencyVerified <;> decide

theorem art31_agency_duty_undetermined_iff (agentHandled agencyVerified : FactStatus) :
    (art31Agency.expected agentHandled agencyVerified).dutyApplies = .undetermined ↔
      agentHandled = .undetermined := by
  cases agentHandled <;> cases agencyVerified <;> decide

theorem art31_agency_violation_iff (agentHandled agencyVerified : FactStatus) :
    (art31Agency.expected agentHandled agencyVerified).violated = .established ↔
      agentHandled = .established ∧ agencyVerified = .negated := by
  cases agentHandled <;> cases agencyVerified <;> decide

theorem art31_agency_violation_negated_iff (agentHandled agencyVerified : FactStatus) :
    (art31Agency.expected agentHandled agencyVerified).violated = .negated ↔
      agentHandled = .negated ∨ agencyVerified = .established := by
  cases agentHandled <;> cases agencyVerified <;> decide

theorem art31_agency_violation_undetermined_iff (agentHandled agencyVerified : FactStatus) :
    (art31Agency.expected agentHandled agencyVerified).violated = .undetermined ↔
      agentHandled ≠ .negated ∧ agencyVerified ≠ .established ∧
        (agentHandled = .undetermined ∨ agencyVerified = .undetermined) := by
  cases agentHandled <;> cases agencyVerified <;> decide

theorem art31_agency_boundaries :
    (art31Agency.expected .established .negated).violated = .established ∧
    (art31Agency.expected .established .established).violated = .negated ∧
    (art31Agency.expected .negated .negated).violated = .negated ∧
    (art31Agency.expected .established .negated).dutyApplies = .established := by
  decide

theorem art31_agency_unknown_boundaries :
    (art31Agency.expected .established .undetermined).violated = .undetermined ∧
    (art31Agency.expected .undetermined .negated).violated = .undetermined ∧
    (art31Agency.expected .undetermined .established).violated = .negated ∧
    (art31Agency.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-! ## 第31条：受益人不为客户本人时识别并核实受益人身份的义务成立，以及未履行的违反成立 -/

/-- 第31条第2款的两项结论：受益人不为客户本人时识别并核实受益人身份的义务成立，以及未履行的违反成立。 -/
@[legal_model] structure Art31BeneficiaryOutcome where
  /-- 识别并核实受益人身份的义务成立。 -/
  dutyApplies : FactStatus
  /-- 未识别并核实受益人的身份。 -/
  violated : FactStatus

@[legal_model] def art31Beneficiary :
    LegalModel (FactStatus → FactStatus → FactStatus → Art31BeneficiaryOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 31, "2"⟩,
       "金融机构与客户订立人身保险、信托等合同，合同的受益人不是客户本人的，金融机构应当识别并核实受益人的身份。"⟩
     methods := [.literal]
     conclusion := "订立人身保险、信托等合同（`contractConcluded`）且受益人不是客户本人（`beneficiaryNotCustomer`）时，识别并核实受益人的身份的义务成立；义务成立而未依规核实（`beneficiaryVerified` 明确否定）时违反成立。"
     scopeNote := "只核第31条第2款。合同类型限于人身保险、信托等合同，受益人是否为客户本人作为外部事实提供；受益人身份的识别与核实是否完成亦作为外部事实。合同是否成立、是否属于“等合同”范围不在本模型判断。"
     externalFacts := [
       "金融机构与客户订立人身保险、信托等合同的事实",
       "合同受益人不是客户本人的事实",
       "金融机构识别并核实受益人身份的事实"
     ] },
   fun contractConcluded beneficiaryNotCustomer beneficiaryVerified =>
     { dutyApplies := contractConcluded.and beneficiaryNotCustomer
       violated := (contractConcluded.and beneficiaryNotCustomer).and beneficiaryVerified.not }⟩

theorem art31_beneficiary_duty_iff (contractConcluded beneficiaryNotCustomer beneficiaryVerified : FactStatus) :
    (art31Beneficiary.expected contractConcluded beneficiaryNotCustomer beneficiaryVerified).dutyApplies = .established ↔
      contractConcluded = .established ∧ beneficiaryNotCustomer = .established := by
  cases contractConcluded <;> cases beneficiaryNotCustomer <;> cases beneficiaryVerified <;> decide

theorem art31_beneficiary_duty_negated_iff (contractConcluded beneficiaryNotCustomer beneficiaryVerified : FactStatus) :
    (art31Beneficiary.expected contractConcluded beneficiaryNotCustomer beneficiaryVerified).dutyApplies = .negated ↔
      contractConcluded = .negated ∨ beneficiaryNotCustomer = .negated := by
  cases contractConcluded <;> cases beneficiaryNotCustomer <;> cases beneficiaryVerified <;> decide

theorem art31_beneficiary_duty_undetermined_iff (contractConcluded beneficiaryNotCustomer beneficiaryVerified : FactStatus) :
    (art31Beneficiary.expected contractConcluded beneficiaryNotCustomer beneficiaryVerified).dutyApplies = .undetermined ↔
      contractConcluded ≠ .negated ∧ beneficiaryNotCustomer ≠ .negated ∧
        (contractConcluded = .undetermined ∨ beneficiaryNotCustomer = .undetermined) := by
  cases contractConcluded <;> cases beneficiaryNotCustomer <;> cases beneficiaryVerified <;> decide

theorem art31_beneficiary_violation_iff (contractConcluded beneficiaryNotCustomer beneficiaryVerified : FactStatus) :
    (art31Beneficiary.expected contractConcluded beneficiaryNotCustomer beneficiaryVerified).violated = .established ↔
      contractConcluded = .established ∧ beneficiaryNotCustomer = .established ∧ beneficiaryVerified = .negated := by
  cases contractConcluded <;> cases beneficiaryNotCustomer <;> cases beneficiaryVerified <;> decide

theorem art31_beneficiary_violation_negated_iff (contractConcluded beneficiaryNotCustomer beneficiaryVerified : FactStatus) :
    (art31Beneficiary.expected contractConcluded beneficiaryNotCustomer beneficiaryVerified).violated = .negated ↔
      contractConcluded = .negated ∨ beneficiaryNotCustomer = .negated ∨ beneficiaryVerified = .established := by
  cases contractConcluded <;> cases beneficiaryNotCustomer <;> cases beneficiaryVerified <;> decide

theorem art31_beneficiary_violation_undetermined_iff (contractConcluded beneficiaryNotCustomer beneficiaryVerified : FactStatus) :
    (art31Beneficiary.expected contractConcluded beneficiaryNotCustomer beneficiaryVerified).violated = .undetermined ↔
      contractConcluded ≠ .negated ∧ beneficiaryNotCustomer ≠ .negated ∧ beneficiaryVerified ≠ .established ∧
        (contractConcluded = .undetermined ∨ beneficiaryNotCustomer = .undetermined ∨ beneficiaryVerified = .undetermined) := by
  cases contractConcluded <;> cases beneficiaryNotCustomer <;> cases beneficiaryVerified <;> decide

theorem art31_beneficiary_boundaries :
    (art31Beneficiary.expected .established .established .negated).violated = .established ∧
    (art31Beneficiary.expected .established .established .established).violated = .negated ∧
    (art31Beneficiary.expected .negated .established .negated).violated = .negated ∧
    (art31Beneficiary.expected .established .negated .undetermined).dutyApplies = .negated := by
  decide

theorem art31_beneficiary_unknown_boundaries :
    (art31Beneficiary.expected .established .established .undetermined).violated = .undetermined ∧
    (art31Beneficiary.expected .established .undetermined .negated).violated = .undetermined ∧
    (art31Beneficiary.expected .undetermined .established .negated).violated = .undetermined ∧
    (art31Beneficiary.expected .established .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-! ## 第35条：大额交易报告义务成立，以及未及时报告的违反成立 -/

/-- 第35条第1款的两项结论：大额交易报告义务成立，以及未及时报告的违反成立。 -/
@[legal_model] structure Art35LargeReportOutcome where
  /-- 大额交易报告义务成立。 -/
  dutyApplies : FactStatus
  /-- 未及时向反洗钱监测分析机构报告。 -/
  violated : FactStatus

@[legal_model] def art35LargeReport :
    LegalModel (FactStatus → FactStatus → Art35LargeReportOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 35, "1"⟩,
       "金融机构应当按照规定执行大额交易报告制度，客户单笔交易或者在一定期限内的累计交易超过规定金额的，应当及时向反洗钱监测分析机构报告。"⟩
     methods := [.literal]
     conclusion := "客户单笔交易或者在一定期限内的累计交易超过规定金额（`overThreshold`）时，向反洗钱监测分析机构及时报告的义务成立；超过金额确认而未及时报告时违反成立。"
     scopeNote := "只核第35条第1款的大额交易报告义务。规定金额、一定期限的计算口径以及单笔或者累计是否超过规定金额由外部事实提供；“及时”的判断亦作为外部事实。大额交易报告的标准与豁免不在本模型展开。"
     externalFacts := [
       "客户单笔交易或者在一定期限内的累计交易超过规定金额的事实",
       "金融机构及时向反洗钱监测分析机构报告的事实"
     ] },
   fun overThreshold reported =>
     { dutyApplies := overThreshold
       violated := overThreshold.and reported.not }⟩

theorem art35_large_duty_iff (overThreshold reported : FactStatus) :
    (art35LargeReport.expected overThreshold reported).dutyApplies = .established ↔
      overThreshold = .established := by
  cases overThreshold <;> cases reported <;> decide

theorem art35_large_duty_negated_iff (overThreshold reported : FactStatus) :
    (art35LargeReport.expected overThreshold reported).dutyApplies = .negated ↔
      overThreshold = .negated := by
  cases overThreshold <;> cases reported <;> decide

theorem art35_large_duty_undetermined_iff (overThreshold reported : FactStatus) :
    (art35LargeReport.expected overThreshold reported).dutyApplies = .undetermined ↔
      overThreshold = .undetermined := by
  cases overThreshold <;> cases reported <;> decide

theorem art35_large_violation_iff (overThreshold reported : FactStatus) :
    (art35LargeReport.expected overThreshold reported).violated = .established ↔
      overThreshold = .established ∧ reported = .negated := by
  cases overThreshold <;> cases reported <;> decide

theorem art35_large_violation_negated_iff (overThreshold reported : FactStatus) :
    (art35LargeReport.expected overThreshold reported).violated = .negated ↔
      overThreshold = .negated ∨ reported = .established := by
  cases overThreshold <;> cases reported <;> decide

theorem art35_large_violation_undetermined_iff (overThreshold reported : FactStatus) :
    (art35LargeReport.expected overThreshold reported).violated = .undetermined ↔
      overThreshold ≠ .negated ∧ reported ≠ .established ∧
        (overThreshold = .undetermined ∨ reported = .undetermined) := by
  cases overThreshold <;> cases reported <;> decide

theorem art35_large_boundaries :
    (art35LargeReport.expected .established .negated).violated = .established ∧
    (art35LargeReport.expected .established .established).violated = .negated ∧
    (art35LargeReport.expected .negated .negated).violated = .negated ∧
    (art35LargeReport.expected .established .negated).dutyApplies = .established := by
  decide

theorem art35_large_unknown_boundaries :
    (art35LargeReport.expected .established .undetermined).violated = .undetermined ∧
    (art35LargeReport.expected .undetermined .negated).violated = .undetermined ∧
    (art35LargeReport.expected .undetermined .established).violated = .negated ∧
    (art35LargeReport.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-! ## 第35条：可疑交易报告义务成立，以及未及时提交报告的违反成立 -/

/-- 第35条第2款前段的两项结论：可疑交易报告义务成立，以及未及时提交报告的违反成立。 -/
@[legal_model] structure Art35SuspiciousReportOutcome where
  /-- 可疑交易报告义务成立。 -/
  dutyApplies : FactStatus
  /-- 未及时向反洗钱监测分析机构提交可疑交易报告。 -/
  violated : FactStatus

@[legal_model] def art35SuspiciousReport :
    LegalModel (FactStatus → FactStatus → Art35SuspiciousReportOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 35, "2"⟩,
       "金融机构应当按照规定执行可疑交易报告制度，制定并不断优化监测标准，有效识别、分析可疑交易活动，及时向反洗钱监测分析机构提交可疑交易报告；提交可疑交易报告的情况应当保密。"⟩
     methods := [.literal]
     conclusion := "识别、分析出可疑交易活动（`suspiciousTransaction`）时，及时向反洗钱监测分析机构提交可疑交易报告的义务成立；识别出可疑交易而未及时提交时违反成立。"
     scopeNote := "只核第35条第2款前段的可疑交易报告义务。监测标准的制定与优化、可疑交易判断标准的适用作为外部事实，不在本模型展开；提交报告情况的保密义务见相邻模型。"
     externalFacts := [
       "金融机构识别、分析出可疑交易活动的事实",
       "金融机构及时向反洗钱监测分析机构提交可疑交易报告的事实"
     ] },
   fun suspiciousTransaction submitted =>
     { dutyApplies := suspiciousTransaction
       violated := suspiciousTransaction.and submitted.not }⟩

theorem art35_suspicious_duty_iff (suspiciousTransaction submitted : FactStatus) :
    (art35SuspiciousReport.expected suspiciousTransaction submitted).dutyApplies = .established ↔
      suspiciousTransaction = .established := by
  cases suspiciousTransaction <;> cases submitted <;> decide

theorem art35_suspicious_duty_negated_iff (suspiciousTransaction submitted : FactStatus) :
    (art35SuspiciousReport.expected suspiciousTransaction submitted).dutyApplies = .negated ↔
      suspiciousTransaction = .negated := by
  cases suspiciousTransaction <;> cases submitted <;> decide

theorem art35_suspicious_duty_undetermined_iff (suspiciousTransaction submitted : FactStatus) :
    (art35SuspiciousReport.expected suspiciousTransaction submitted).dutyApplies = .undetermined ↔
      suspiciousTransaction = .undetermined := by
  cases suspiciousTransaction <;> cases submitted <;> decide

theorem art35_suspicious_violation_iff (suspiciousTransaction submitted : FactStatus) :
    (art35SuspiciousReport.expected suspiciousTransaction submitted).violated = .established ↔
      suspiciousTransaction = .established ∧ submitted = .negated := by
  cases suspiciousTransaction <;> cases submitted <;> decide

theorem art35_suspicious_violation_negated_iff (suspiciousTransaction submitted : FactStatus) :
    (art35SuspiciousReport.expected suspiciousTransaction submitted).violated = .negated ↔
      suspiciousTransaction = .negated ∨ submitted = .established := by
  cases suspiciousTransaction <;> cases submitted <;> decide

theorem art35_suspicious_violation_undetermined_iff (suspiciousTransaction submitted : FactStatus) :
    (art35SuspiciousReport.expected suspiciousTransaction submitted).violated = .undetermined ↔
      suspiciousTransaction ≠ .negated ∧ submitted ≠ .established ∧
        (suspiciousTransaction = .undetermined ∨ submitted = .undetermined) := by
  cases suspiciousTransaction <;> cases submitted <;> decide

theorem art35_suspicious_boundaries :
    (art35SuspiciousReport.expected .established .negated).violated = .established ∧
    (art35SuspiciousReport.expected .established .established).violated = .negated ∧
    (art35SuspiciousReport.expected .negated .negated).violated = .negated ∧
    (art35SuspiciousReport.expected .established .negated).dutyApplies = .established := by
  decide

theorem art35_suspicious_unknown_boundaries :
    (art35SuspiciousReport.expected .established .undetermined).violated = .undetermined ∧
    (art35SuspiciousReport.expected .undetermined .negated).violated = .undetermined ∧
    (art35SuspiciousReport.expected .undetermined .established).violated = .negated ∧
    (art35SuspiciousReport.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-! ## 第35条：提交可疑交易报告情况的保密义务成立，以及泄露的违反成立 -/

/-- 第35条第2款末句的两项结论：提交可疑交易报告情况的保密义务成立，以及泄露的违反成立。 -/
@[legal_model] structure Art35ConfidentialityOutcome where
  /-- 提交可疑交易报告情况的保密义务成立。 -/
  dutyApplies : FactStatus
  /-- 披露提交可疑交易报告的情况。 -/
  violated : FactStatus

@[legal_model] def art35Confidentiality :
    LegalModel (FactStatus → FactStatus → Art35ConfidentialityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 35, "2"⟩,
       "金融机构应当按照规定执行可疑交易报告制度，制定并不断优化监测标准，有效识别、分析可疑交易活动，及时向反洗钱监测分析机构提交可疑交易报告；提交可疑交易报告的情况应当保密。"⟩
     methods := [.literal]
     conclusion := "提交可疑交易报告（`reportSubmitted`）后，提交情况的保密义务成立；已提交报告而披露提交情况（`disclosed` 确认）时违反成立。"
     scopeNote := "只核第35条第2款末句的保密义务。提交报告的事实与是否披露由外部事实提供；向谁披露、是否属于依法提供等抗辩不在本模型判断。保密义务的例外不在本模型展开。"
     externalFacts := [
       "金融机构提交了可疑交易报告的事实",
       "披露提交可疑交易报告情况的事实"
     ] },
   fun reportSubmitted disclosed =>
     { dutyApplies := reportSubmitted
       violated := reportSubmitted.and disclosed.not }⟩

theorem art35_confidential_duty_iff (reportSubmitted disclosed : FactStatus) :
    (art35Confidentiality.expected reportSubmitted disclosed).dutyApplies = .established ↔
      reportSubmitted = .established := by
  cases reportSubmitted <;> cases disclosed <;> decide

theorem art35_confidential_duty_negated_iff (reportSubmitted disclosed : FactStatus) :
    (art35Confidentiality.expected reportSubmitted disclosed).dutyApplies = .negated ↔
      reportSubmitted = .negated := by
  cases reportSubmitted <;> cases disclosed <;> decide

theorem art35_confidential_duty_undetermined_iff (reportSubmitted disclosed : FactStatus) :
    (art35Confidentiality.expected reportSubmitted disclosed).dutyApplies = .undetermined ↔
      reportSubmitted = .undetermined := by
  cases reportSubmitted <;> cases disclosed <;> decide

theorem art35_confidential_violation_iff (reportSubmitted disclosed : FactStatus) :
    (art35Confidentiality.expected reportSubmitted disclosed).violated = .established ↔
      reportSubmitted = .established ∧ disclosed = .negated := by
  cases reportSubmitted <;> cases disclosed <;> decide

theorem art35_confidential_violation_negated_iff (reportSubmitted disclosed : FactStatus) :
    (art35Confidentiality.expected reportSubmitted disclosed).violated = .negated ↔
      reportSubmitted = .negated ∨ disclosed = .established := by
  cases reportSubmitted <;> cases disclosed <;> decide

theorem art35_confidential_violation_undetermined_iff (reportSubmitted disclosed : FactStatus) :
    (art35Confidentiality.expected reportSubmitted disclosed).violated = .undetermined ↔
      reportSubmitted ≠ .negated ∧ disclosed ≠ .established ∧
        (reportSubmitted = .undetermined ∨ disclosed = .undetermined) := by
  cases reportSubmitted <;> cases disclosed <;> decide

theorem art35_confidential_boundaries :
    (art35Confidentiality.expected .established .negated).violated = .established ∧
    (art35Confidentiality.expected .established .established).violated = .negated ∧
    (art35Confidentiality.expected .negated .negated).violated = .negated ∧
    (art35Confidentiality.expected .established .negated).dutyApplies = .established := by
  decide

theorem art35_confidential_unknown_boundaries :
    (art35Confidentiality.expected .established .undetermined).violated = .undetermined ∧
    (art35Confidentiality.expected .undetermined .negated).violated = .undetermined ∧
    (art35Confidentiality.expected .undetermined .established).violated = .negated ∧
    (art35Confidentiality.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-! ## 第38条：配合客户尽职调查的义务成立，以及拒不配合的违反成立 -/

/-- 第38条第1款的两项结论：配合客户尽职调查的义务成立，以及拒不配合的违反成立。 -/
@[legal_model] structure Art38CooperationOutcome where
  /-- 配合金融机构客户尽职调查的义务成立。 -/
  dutyApplies : FactStatus
  /-- 未配合客户尽职调查，或者未提供真实、准确、完整、如实的相关资料。 -/
  violated : FactStatus

@[legal_model] def art38Cooperation :
    LegalModel (FactStatus → FactStatus → Art38CooperationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 38, "1"⟩,
       "与金融机构存在业务关系的单位和个人应当配合金融机构的客户尽职调查，提供真实有效的身份证件或者其他身份证明文件，准确、完整填报身份信息，如实提供与交易和资金相关的资料。"⟩
     methods := [.literal]
     conclusion := "与金融机构存在业务关系（`inBusinessRelationship`）时，配合客户尽职调查的义务成立；存在业务关系而未依规配合时违反成立。"
     scopeNote := "只核第38条第1款的配合义务。是否存在业务关系、所提供的身份证件与资料是否真实有效、身份信息与交易资料是否准确完整如实，均作为外部事实提供。金融机构能否采取风险管理措施见相邻模型。"
     externalFacts := [
       "单位和个人与金融机构存在业务关系的事实",
       "单位和个人配合客户尽职调查、提供真实有效证件并如实提供资料的事实"
     ] },
   fun inBusinessRelationship cooperates =>
     { dutyApplies := inBusinessRelationship
       violated := inBusinessRelationship.and cooperates.not }⟩

theorem art38_duty_iff (inBusinessRelationship cooperates : FactStatus) :
    (art38Cooperation.expected inBusinessRelationship cooperates).dutyApplies = .established ↔
      inBusinessRelationship = .established := by
  cases inBusinessRelationship <;> cases cooperates <;> decide

theorem art38_duty_negated_iff (inBusinessRelationship cooperates : FactStatus) :
    (art38Cooperation.expected inBusinessRelationship cooperates).dutyApplies = .negated ↔
      inBusinessRelationship = .negated := by
  cases inBusinessRelationship <;> cases cooperates <;> decide

theorem art38_duty_undetermined_iff (inBusinessRelationship cooperates : FactStatus) :
    (art38Cooperation.expected inBusinessRelationship cooperates).dutyApplies = .undetermined ↔
      inBusinessRelationship = .undetermined := by
  cases inBusinessRelationship <;> cases cooperates <;> decide

theorem art38_violation_iff (inBusinessRelationship cooperates : FactStatus) :
    (art38Cooperation.expected inBusinessRelationship cooperates).violated = .established ↔
      inBusinessRelationship = .established ∧ cooperates = .negated := by
  cases inBusinessRelationship <;> cases cooperates <;> decide

theorem art38_violation_negated_iff (inBusinessRelationship cooperates : FactStatus) :
    (art38Cooperation.expected inBusinessRelationship cooperates).violated = .negated ↔
      inBusinessRelationship = .negated ∨ cooperates = .established := by
  cases inBusinessRelationship <;> cases cooperates <;> decide

theorem art38_violation_undetermined_iff (inBusinessRelationship cooperates : FactStatus) :
    (art38Cooperation.expected inBusinessRelationship cooperates).violated = .undetermined ↔
      inBusinessRelationship ≠ .negated ∧ cooperates ≠ .established ∧
        (inBusinessRelationship = .undetermined ∨ cooperates = .undetermined) := by
  cases inBusinessRelationship <;> cases cooperates <;> decide

theorem art38_boundaries :
    (art38Cooperation.expected .established .negated).violated = .established ∧
    (art38Cooperation.expected .established .established).violated = .negated ∧
    (art38Cooperation.expected .negated .negated).violated = .negated ∧
    (art38Cooperation.expected .established .negated).dutyApplies = .established := by
  decide

theorem art38_unknown_boundaries :
    (art38Cooperation.expected .established .undetermined).violated = .undetermined ∧
    (art38Cooperation.expected .undetermined .negated).violated = .undetermined ∧
    (art38Cooperation.expected .undetermined .established).violated = .negated ∧
    (art38Cooperation.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-! ## 第38条：采取限制或者拒绝办理业务、终止业务关系等洗钱风险管理措施的事由与程序要件 -/

/-- 第38条第2款：采取限制或者拒绝办理业务、终止业务关系等洗钱风险管理措施的事由与程序要件。 -/
@[legal_model] def art38RiskMeasures :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 38, "2"⟩,
       "单位和个人拒不配合金融机构依照本法采取的合理的客户尽职调查措施的，金融机构按照规定的程序，可以采取限制或者拒绝办理业务、终止业务关系等洗钱风险管理措施，并根据情况提交可疑交易报告。"⟩
     methods := [.literal]
     conclusion := "拒不配合合理的客户尽职调查措施（`refusesCooperation`）、所采取的是合理的客户尽职调查措施（`reasonableMeasures`），且按照规定程序采取措施（`prescribedProcedure`）均确认时，采取洗钱风险管理措施的要件成立；任一明确否定即否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第38条第2款“可以采取”风险管理措施的事由与程序要件，输出表示要件是否成立（确认即对应可以采取），不判断金融机构实际是否采取、采取何种措施或是否提交可疑交易报告。措施是否合理、是否符合本法以及规定程序的具体内容，作为外部事实提供。"
     externalFacts := [
       "单位和个人拒不配合金融机构依照本法采取的合理的客户尽职调查措施的事实",
       "金融机构采取的是合理的客户尽职调查措施的事实",
       "金融机构按照规定程序采取限制或者拒绝办理业务、终止业务关系等洗钱风险管理措施的事实"
     ] },
   fun refusesCooperation reasonableMeasures prescribedProcedure =>
     refusesCooperation.and (reasonableMeasures.and prescribedProcedure)⟩

theorem art38_measures_iff (refusesCooperation reasonableMeasures prescribedProcedure : FactStatus) :
    art38RiskMeasures.expected refusesCooperation reasonableMeasures prescribedProcedure = .established ↔
      refusesCooperation = .established ∧ reasonableMeasures = .established ∧ prescribedProcedure = .established := by
  cases refusesCooperation <;> cases reasonableMeasures <;> cases prescribedProcedure <;> decide

theorem art38_measures_negated_iff (refusesCooperation reasonableMeasures prescribedProcedure : FactStatus) :
    art38RiskMeasures.expected refusesCooperation reasonableMeasures prescribedProcedure = .negated ↔
      refusesCooperation = .negated ∨ reasonableMeasures = .negated ∨ prescribedProcedure = .negated := by
  cases refusesCooperation <;> cases reasonableMeasures <;> cases prescribedProcedure <;> decide

theorem art38_measures_undetermined_iff (refusesCooperation reasonableMeasures prescribedProcedure : FactStatus) :
    art38RiskMeasures.expected refusesCooperation reasonableMeasures prescribedProcedure = .undetermined ↔
      refusesCooperation ≠ .negated ∧ reasonableMeasures ≠ .negated ∧ prescribedProcedure ≠ .negated ∧
        (refusesCooperation = .undetermined ∨ reasonableMeasures = .undetermined ∨ prescribedProcedure = .undetermined) := by
  cases refusesCooperation <;> cases reasonableMeasures <;> cases prescribedProcedure <;> decide

theorem art38_measures_boundaries :
    art38RiskMeasures.expected .established .established .established = .established ∧
    art38RiskMeasures.expected .established .established .negated = .negated ∧
    art38RiskMeasures.expected .negated .established .established = .negated ∧
    art38RiskMeasures.expected .established .undetermined .established = .undetermined := by
  decide

theorem art38_measures_unknown_boundaries :
    art38RiskMeasures.expected .established .established .undetermined = .undetermined ∧
    art38RiskMeasures.expected .established .undetermined .established = .undetermined ∧
    art38RiskMeasures.expected .negated .undetermined .undetermined = .negated ∧
    art38RiskMeasures.expected .undetermined .undetermined .undetermined = .undetermined := by
  decide

/-! ## 第39条：异议处理与答复义务成立，以及未在期限内处理答复的违反成立 -/

/-- 第39条第1款前段的两项结论：异议处理与答复义务成立，以及未在期限内处理答复的违反成立。 -/
@[legal_model] structure Art39ObjectionOutcome where
  /-- 对异议进行处理并将结果答复当事人的义务成立。 -/
  dutyApplies : FactStatus
  /-- 未在十五日内处理并答复，或者涉及客户基本的、必需的金融服务时未及时处理并答复。 -/
  violated : FactStatus

@[legal_model] def art39Objection :
    LegalModel (FactStatus → FactStatus → Art39ObjectionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 39, "1"⟩,
       "单位和个人对金融机构采取洗钱风险管理措施有异议的，可以向金融机构提出。金融机构应当在十五日内进行处理，并将结果答复当事人；涉及客户基本的、必需的金融服务的，应当及时处理并答复当事人。相关单位和个人逾期未收到答复，或者对处理结果不满意的，可以向反洗钱行政主管部门投诉。"⟩
     methods := [.literal]
     conclusion := "对金融机构采取洗钱风险管理措施提出异议（`objectionRaised`）时，处理并答复异议的义务成立；提出异议而未依规在期限内处理并答复时违反成立。"
     scopeNote := "只核第39条第1款前段的异议处理与答复义务。十五日期限作为数值常量 `art39ReplyDays` 单列，涉及客户基本的、必需的金融服务时的“及时”判断作为外部事实。“异议是否成立”“处理结果是否妥当”不在本模型判断；投诉与诉讼权利见相邻模型及第2款。"
     externalFacts := [
       "单位和个人对金融机构采取洗钱风险管理措施提出异议的事实",
       "金融机构在十五日内处理并答复，或者对涉及基本、必需金融服务及时处理并答复的事实"
     ] },
   fun objectionRaised replied =>
     { dutyApplies := objectionRaised
       violated := objectionRaised.and replied.not }⟩

theorem art39_duty_iff (objectionRaised replied : FactStatus) :
    (art39Objection.expected objectionRaised replied).dutyApplies = .established ↔
      objectionRaised = .established := by
  cases objectionRaised <;> cases replied <;> decide

theorem art39_duty_negated_iff (objectionRaised replied : FactStatus) :
    (art39Objection.expected objectionRaised replied).dutyApplies = .negated ↔
      objectionRaised = .negated := by
  cases objectionRaised <;> cases replied <;> decide

theorem art39_duty_undetermined_iff (objectionRaised replied : FactStatus) :
    (art39Objection.expected objectionRaised replied).dutyApplies = .undetermined ↔
      objectionRaised = .undetermined := by
  cases objectionRaised <;> cases replied <;> decide

theorem art39_violation_iff (objectionRaised replied : FactStatus) :
    (art39Objection.expected objectionRaised replied).violated = .established ↔
      objectionRaised = .established ∧ replied = .negated := by
  cases objectionRaised <;> cases replied <;> decide

theorem art39_violation_negated_iff (objectionRaised replied : FactStatus) :
    (art39Objection.expected objectionRaised replied).violated = .negated ↔
      objectionRaised = .negated ∨ replied = .established := by
  cases objectionRaised <;> cases replied <;> decide

theorem art39_violation_undetermined_iff (objectionRaised replied : FactStatus) :
    (art39Objection.expected objectionRaised replied).violated = .undetermined ↔
      objectionRaised ≠ .negated ∧ replied ≠ .established ∧
        (objectionRaised = .undetermined ∨ replied = .undetermined) := by
  cases objectionRaised <;> cases replied <;> decide

theorem art39_boundaries :
    (art39Objection.expected .established .negated).violated = .established ∧
    (art39Objection.expected .established .established).violated = .negated ∧
    (art39Objection.expected .negated .negated).violated = .negated ∧
    (art39Objection.expected .established .negated).dutyApplies = .established := by
  decide

theorem art39_unknown_boundaries :
    (art39Objection.expected .established .undetermined).violated = .undetermined ∧
    (art39Objection.expected .undetermined .negated).violated = .undetermined ∧
    (art39Objection.expected .undetermined .established).violated = .negated ∧
    (art39Objection.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-! ## 第39条：逾期未收到答复或者对处理结果不满意时投诉事由成立 -/

/-- 第39条第1款末句：逾期未收到答复或者对处理结果不满意时投诉事由成立。 -/
@[legal_model] def art39ComplaintGround :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 39, "1"⟩,
       "单位和个人对金融机构采取洗钱风险管理措施有异议的，可以向金融机构提出。金融机构应当在十五日内进行处理，并将结果答复当事人；涉及客户基本的、必需的金融服务的，应当及时处理并答复当事人。相关单位和个人逾期未收到答复，或者对处理结果不满意的，可以向反洗钱行政主管部门投诉。"⟩
     methods := [.literal]
     conclusion := "逾期未收到答复（`noReplyInTime`）或者对处理结果不满意（`dissatisfied`）任一确认时，向反洗钱行政主管部门投诉的事由成立；两者均明确否定时投诉事由否定；均未确认而仍有未核实项时未定。"
     scopeNote := "只核第39条第1款末句的投诉事由（逾期未收到答复或者对处理结果不满意），不判断投诉是否被受理、处理结果如何，也不展开第2款直接向人民法院提起诉讼的权利。是否逾期、是否对处理结果不满意作为外部事实提供。"
     externalFacts := [
       "单位和个人逾期未收到答复的事实",
       "单位和个人对处理结果不满意的事实"
     ] },
   fun noReplyInTime dissatisfied =>
     noReplyInTime.or dissatisfied⟩

theorem art39_complaint_iff (noReplyInTime dissatisfied : FactStatus) :
    art39ComplaintGround.expected noReplyInTime dissatisfied = .established ↔
      noReplyInTime = .established ∨ dissatisfied = .established := by
  cases noReplyInTime <;> cases dissatisfied <;> decide

theorem art39_complaint_negated_iff (noReplyInTime dissatisfied : FactStatus) :
    art39ComplaintGround.expected noReplyInTime dissatisfied = .negated ↔
      noReplyInTime = .negated ∧ dissatisfied = .negated := by
  cases noReplyInTime <;> cases dissatisfied <;> decide

theorem art39_complaint_undetermined_iff (noReplyInTime dissatisfied : FactStatus) :
    art39ComplaintGround.expected noReplyInTime dissatisfied = .undetermined ↔
      noReplyInTime ≠ .established ∧ dissatisfied ≠ .established ∧
        (noReplyInTime = .undetermined ∨ dissatisfied = .undetermined) := by
  cases noReplyInTime <;> cases dissatisfied <;> decide

theorem art39_complaint_boundaries :
    art39ComplaintGround.expected .established .negated = .established ∧
    art39ComplaintGround.expected .negated .established = .established ∧
    art39ComplaintGround.expected .negated .negated = .negated ∧
    art39ComplaintGround.expected .undetermined .negated = .undetermined := by
  decide

theorem art39_complaint_unknown_boundaries :
    art39ComplaintGround.expected .undetermined .negated = .undetermined ∧
    art39ComplaintGround.expected .negated .undetermined = .undetermined ∧
    art39ComplaintGround.expected .undetermined .undetermined = .undetermined ∧
    art39ComplaintGround.expected .established .undetermined = .established := by
  decide

/-! ## 第40条：对名单所列对象采取反洗钱特别预防措施的义务与违反（第1款义务来源，第3款措施内容） -/

/-- 第40条：对名单所列对象采取反洗钱特别预防措施的义务与违反（第1款义务来源，第3款措施内容）。 -/
@[legal_model] structure Art40MeasuresOutcome where
  /-- 采取反洗钱特别预防措施的义务成立。 -/
  dutyApplies : FactStatus
  /-- 向名单所列对象等提供金融等服务或者资金、资产，或者未立即限制相关资金、资产转移。 -/
  violated : FactStatus

@[legal_model] def art40SpecialMeasures :
    LegalModel (FactStatus → FactStatus → FactStatus → Art40MeasuresOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 40, "3"⟩,
       "反洗钱特别预防措施包括立即停止向名单所列对象及其代理人、受其指使的组织和人员、其直接或者间接控制的组织提供金融等服务或者资金、资产，立即限制相关资金、资产转移等。"⟩
     methods := [.literal]
     conclusion := "对象属于第40条第1款名单所列对象及其代理人、受其指使的组织和人员、其直接或者间接控制的组织（`listedObject`）确认，且向其提供金融等服务或者资金、资产（`providesServiceOrAssets`）与未立即限制相关资金、资产转移（`failsToRestrictTransfer`）任一确认时，违反第40条反洗钱特别预防措施要求成立；对象不在名单范围，或者两项行为均明确否定时违反否定；对象在名单范围而行为均未核实时未定。"
     scopeNote := "只核第40条对名单所列对象采取反洗钱特别预防措施的义务与违反。对象是否属于名单所列对象及其代理人、受其指使的组织和人员、其直接或者间接控制的组织由外部事实提供；名单的认定、异议复核与行政复议、被限制资金资产的申请使用以及善意第三人保护不在本模型展开。金融机构对该名单的核查与报告义务见第41条模型。"
     externalFacts := [
       "对象属于第40条第1款名单所列对象及其代理人、受其指使的组织和人员、其直接或者间接控制的组织的事实",
       "向名单所列对象等提供金融等服务或者资金、资产的事实",
       "未立即限制相关资金、资产转移的事实"
     ] },
   fun listedObject providesServiceOrAssets failsToRestrictTransfer =>
     { dutyApplies := listedObject
       violated := listedObject.and (providesServiceOrAssets.or failsToRestrictTransfer) }⟩

theorem art40_duty_iff (listedObject providesServiceOrAssets failsToRestrictTransfer : FactStatus) :
    (art40SpecialMeasures.expected listedObject providesServiceOrAssets failsToRestrictTransfer).dutyApplies = .established ↔
      listedObject = .established := by
  cases listedObject <;> cases providesServiceOrAssets <;> cases failsToRestrictTransfer <;> decide

theorem art40_duty_negated_iff (listedObject providesServiceOrAssets failsToRestrictTransfer : FactStatus) :
    (art40SpecialMeasures.expected listedObject providesServiceOrAssets failsToRestrictTransfer).dutyApplies = .negated ↔
      listedObject = .negated := by
  cases listedObject <;> cases providesServiceOrAssets <;> cases failsToRestrictTransfer <;> decide

theorem art40_duty_undetermined_iff (listedObject providesServiceOrAssets failsToRestrictTransfer : FactStatus) :
    (art40SpecialMeasures.expected listedObject providesServiceOrAssets failsToRestrictTransfer).dutyApplies = .undetermined ↔
      listedObject = .undetermined := by
  cases listedObject <;> cases providesServiceOrAssets <;> cases failsToRestrictTransfer <;> decide

theorem art40_violation_iff (listedObject providesServiceOrAssets failsToRestrictTransfer : FactStatus) :
    (art40SpecialMeasures.expected listedObject providesServiceOrAssets failsToRestrictTransfer).violated = .established ↔
      listedObject = .established ∧ (providesServiceOrAssets = .established ∨ failsToRestrictTransfer = .established) := by
  cases listedObject <;> cases providesServiceOrAssets <;> cases failsToRestrictTransfer <;> decide

theorem art40_violation_negated_iff (listedObject providesServiceOrAssets failsToRestrictTransfer : FactStatus) :
    (art40SpecialMeasures.expected listedObject providesServiceOrAssets failsToRestrictTransfer).violated = .negated ↔
      listedObject = .negated ∨ (providesServiceOrAssets = .negated ∧ failsToRestrictTransfer = .negated) := by
  cases listedObject <;> cases providesServiceOrAssets <;> cases failsToRestrictTransfer <;> decide

theorem art40_violation_undetermined_iff (listedObject providesServiceOrAssets failsToRestrictTransfer : FactStatus) :
    (art40SpecialMeasures.expected listedObject providesServiceOrAssets failsToRestrictTransfer).violated = .undetermined ↔
      listedObject ≠ .negated ∧ ¬(providesServiceOrAssets = .negated ∧ failsToRestrictTransfer = .negated) ∧
        ¬(listedObject = .established ∧ (providesServiceOrAssets = .established ∨ failsToRestrictTransfer = .established)) := by
  cases listedObject <;> cases providesServiceOrAssets <;> cases failsToRestrictTransfer <;> decide

theorem art40_boundaries :
    (art40SpecialMeasures.expected .established .established .negated).violated = .established ∧
    (art40SpecialMeasures.expected .established .negated .negated).violated = .negated ∧
    (art40SpecialMeasures.expected .negated .established .established).violated = .negated ∧
    (art40SpecialMeasures.expected .established .established .negated).dutyApplies = .established := by
  decide

theorem art40_unknown_boundaries :
    (art40SpecialMeasures.expected .established .undetermined .negated).violated = .undetermined ∧
    (art40SpecialMeasures.expected .undetermined .established .negated).violated = .undetermined ∧
    (art40SpecialMeasures.expected .undetermined .negated .negated).violated = .negated ∧
    (art40SpecialMeasures.expected .undetermined .established .negated).dutyApplies = .undetermined := by
  decide

/-! ## 第41条：名单获取、核查与报告义务成立，以及未履行的违反成立 -/

/-- 第41条的两项结论：名单获取、核查与报告义务成立，以及未履行的违反成立。 -/
@[legal_model] structure Art41ScreeningOutcome where
  /-- 获取名单、核查客户及其交易对象、采取措施并报告的义务成立。 -/
  dutyApplies : FactStatus
  /-- 未识别、评估相关风险并制定相应制度、及时获取名单、核查客户及其交易对象、采取措施或者报告。 -/
  violated : FactStatus

@[legal_model] def art41Screening :
    LegalModel (FactStatus → FactStatus → Art41ScreeningOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 41, "1"⟩,
       "金融机构应当识别、评估相关风险并制定相应的制度，及时获取本法第四十条第一款规定的名单，对客户及其交易对象进行核查，采取相应措施，并向反洗钱行政主管部门报告。"⟩
     methods := [.literal]
     conclusion := "金融机构（`financialInstitution`）确认时，识别、评估相关风险并制定相应制度，及时获取第40条第1款名单，对客户及其交易对象进行核查，采取相应措施并向反洗钱行政主管部门报告的义务成立；是金融机构而未依规履行时违反成立。"
     scopeNote := "只核第41条的名单获取、核查、采取措施与报告义务。金融机构身份是否成立、是否及时获取名单、核查与报告是否完成作为外部事实提供；名单的具体范围与第40条第1款一致，由第40条模型及外部事实承接。"
     externalFacts := [
       "义务主体是金融机构的事实",
       "金融机构识别、评估相关风险并制定制度、及时获取第40条第1款名单、核查客户及其交易对象、采取措施并向反洗钱行政主管部门报告的事实"
     ] },
   fun financialInstitution screenedAndReported =>
     { dutyApplies := financialInstitution
       violated := financialInstitution.and screenedAndReported.not }⟩

theorem art41_duty_iff (financialInstitution screenedAndReported : FactStatus) :
    (art41Screening.expected financialInstitution screenedAndReported).dutyApplies = .established ↔
      financialInstitution = .established := by
  cases financialInstitution <;> cases screenedAndReported <;> decide

theorem art41_duty_negated_iff (financialInstitution screenedAndReported : FactStatus) :
    (art41Screening.expected financialInstitution screenedAndReported).dutyApplies = .negated ↔
      financialInstitution = .negated := by
  cases financialInstitution <;> cases screenedAndReported <;> decide

theorem art41_duty_undetermined_iff (financialInstitution screenedAndReported : FactStatus) :
    (art41Screening.expected financialInstitution screenedAndReported).dutyApplies = .undetermined ↔
      financialInstitution = .undetermined := by
  cases financialInstitution <;> cases screenedAndReported <;> decide

theorem art41_violation_iff (financialInstitution screenedAndReported : FactStatus) :
    (art41Screening.expected financialInstitution screenedAndReported).violated = .established ↔
      financialInstitution = .established ∧ screenedAndReported = .negated := by
  cases financialInstitution <;> cases screenedAndReported <;> decide

theorem art41_violation_negated_iff (financialInstitution screenedAndReported : FactStatus) :
    (art41Screening.expected financialInstitution screenedAndReported).violated = .negated ↔
      financialInstitution = .negated ∨ screenedAndReported = .established := by
  cases financialInstitution <;> cases screenedAndReported <;> decide

theorem art41_violation_undetermined_iff (financialInstitution screenedAndReported : FactStatus) :
    (art41Screening.expected financialInstitution screenedAndReported).violated = .undetermined ↔
      financialInstitution ≠ .negated ∧ screenedAndReported ≠ .established ∧
        (financialInstitution = .undetermined ∨ screenedAndReported = .undetermined) := by
  cases financialInstitution <;> cases screenedAndReported <;> decide

theorem art41_boundaries :
    (art41Screening.expected .established .negated).violated = .established ∧
    (art41Screening.expected .established .established).violated = .negated ∧
    (art41Screening.expected .negated .negated).violated = .negated ∧
    (art41Screening.expected .established .negated).dutyApplies = .established := by
  decide

theorem art41_unknown_boundaries :
    (art41Screening.expected .established .undetermined).violated = .undetermined ∧
    (art41Screening.expected .undetermined .negated).violated = .undetermined ∧
    (art41Screening.expected .undetermined .established).violated = .negated ∧
    (art41Screening.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第39条第1款异议处理期限与异议处理模型的耦合取值锁定。 -/
theorem art39_reply_days_literal :
    art39ReplyDays = 15 ∧
      (art39Objection.expected .established .negated).violated = .established := by
  decide

end CnLaw.Semantics.Economic.AntiMoneyLaundering.ObligationsAndMeasures
