import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LawSource

/-!
# 《中华人民共和国商业银行法》第二章至第四章：设立申请、许可业务与营业规则

本模块承接商业银行法第一批模块未覆盖的 model 条文，形式化第 7、14、15、16、20、21、25、26、
44、45、48、49、52、53 条的程序与行为结构：贷前资信审查与担保、设立申请材料三项与申请书四项记载、
正式申请材料八项及持有注册资本百分之五以上股东的资信资料、经营许可证与登记链条、分支机构申请材料六项与最近二年
财务会计报告、分支机构许可登记、分立合并的公司法适用与监管审批、经营许可证五项禁止行为、
结算业务按期兑现与禁止压单压票退票、金融债券发行与境外借款审批、基本账户唯一、营业时间公告与
不得擅自停业、工作人员五项禁止行为以及任职期间知悉秘密的保密义务。
所有事实认定（申请材料是否齐备、是否符合规定期限、是否存在正当理由等）由主管机关认定，不在本模块
数值结论范围内。第 36 条担保例外、第 73 条罚款幅度及第 84 条以下责任条文由其他模块覆盖。
-/

namespace CnLaw.Semantics.CommercialBankOperations

open CnLaw CnLaw.LawSource CnLaw.LegalModel

@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_03_008", "2015-10-01", ArticleId.ordinary 44, "0"⟩
  quotation := "商业银行办理票据承兑、汇兑、委托收款等结算业务，应当按照规定的期限兑现，收付入账，不得压单、压票或者违反规定退票。有关兑现、收付入账期限的规定应当公布。"

/-- 第15条第5项：持有注册资本百分之五以上股东的资信证明和有关资料。
该门槛的比例口径是股东持有的注册资本额占注册资本总额的比例。 -/
@[legal_source] def majorShareholderSource : SourceText where
  provision := ⟨.registered "cn_03_008", "2015-10-01", ArticleId.ordinary 15, "1.5"⟩
  quotation := "（五）持有注册资本百分之五以上的股东的资信证明和有关资料；"

@[legal_model] structure OperationsJudgments where
  -- 第 7 条
  creditReviewRequired : Bool
  guaranteeRequired : Bool
  repaymentProtected : Bool
  -- 第 14 条
  establishmentApplicationDocCount : Nat
  applicationContentCount : Nat
  applicationContentSufficient : Nat → Bool
  feasibilityReportRequired : Bool
  otherDocumentsRequired : Bool
  -- 第 15 条
  formalApplicationRequired : Bool
  formalApplicationDocCount : Nat
  majorShareholderPercent : Nat
  /-- 第15条第5项的股东资料门槛。`holding` 是该股东持有的注册资本额，`registeredCapital`
  是注册资本总额，两者同单位且均按注册资本口径计。达到 5%（含本数）返回 `some true`，
  未达到返回 `some false`；注册资本为零不能形成比例，返回 `none`（未定），不判为达标。 -/
  majorShareholderDisclosureTrigger : Nat → Nat → Option Bool
  -- 第 16 条
  licenseIssuedOnApproval : Bool
  registrationRequiresLicense : Bool
  registrationAllowed : Bool → Bool
  -- 第 20 条
  branchApplicationDocCount : Nat
  branchApplicationContentCount : Nat
  branchFinancialReportYears : Nat
  branchFinancialYearsSufficient : Nat → Bool
  -- 第 21 条
  branchLicenseIssuedOnApproval : Bool
  branchRegistrationRequiresLicense : Bool
  branchRegistrationAllowed : Bool → Bool
  -- 第 25 条
  companyLawAppliesToSplitMerger : Bool
  regulatorApprovalRequired : Bool
  splitMergerAllowed : Bool → Bool → Bool
  -- 第 26 条
  licenseUseLawfulRequired : Bool
  licenseProhibitionCount : Nat
  forgeryProhibited : Bool
  alterationProhibited : Bool
  transferProhibited : Bool
  leasingProhibited : Bool
  lendingProhibited : Bool
  licenseUseAllowed : Bool → Bool
  -- 第 44 条
  settlementDeadlineHonored : Bool
  billHoldingProhibited : Bool
  illegalReturnProhibited : Bool
  settlementDeadlinePublished : Bool
  settlementOnTime : Nat → Nat → Bool
  -- 第 45 条
  bondIssueApprovalRequired : Bool
  overseasBorrowingApprovalRequired : Bool
  financingAllowed : Bool → Bool
  -- 第 48 条
  autonomousBankChoice : Bool
  maxBasicAccounts : Nat
  basicAccountAllowed : Nat → Bool
  individualNameStorageProhibited : Bool
  -- 第 49 条
  businessHoursAnnounced : Bool
  operateWithinAnnouncedHours : Bool
  arbitraryClosureProhibited : Bool
  arbitraryShorteningProhibited : Bool
  hoursSatisfied : Nat → Nat → Bool
  -- 第 52 条
  staffComplianceRequired : Bool
  staffProhibitionCount : Nat
  briberyProhibited : Bool
  misappropriationProhibited : Bool
  favoritismLendingProhibited : Bool
  outsideEmploymentProhibited : Bool
  otherViolationProhibited : Bool
  -- 第 53 条
  secretTypeCount : Nat
  nonDisclosureRequired : Bool
  stateSecretProtected : Bool
  commercialSecretProtected : Bool

@[legal_model] def moduleJudgments : OperationsJudgments where
  creditReviewRequired := true
  guaranteeRequired := true
  repaymentProtected := true
  establishmentApplicationDocCount := 3
  applicationContentCount := 4
  applicationContentSufficient := fun n => decide (4 ≤ n)
  feasibilityReportRequired := true
  otherDocumentsRequired := true
  formalApplicationRequired := true
  formalApplicationDocCount := 8
  majorShareholderPercent := 5
  majorShareholderDisclosureTrigger := fun holding registeredCapital =>
    if registeredCapital = 0 then none
    else some (decide (5 * registeredCapital ≤ 100 * holding))
  licenseIssuedOnApproval := true
  registrationRequiresLicense := true
  registrationAllowed := fun licensed => licensed
  branchApplicationDocCount := 6
  branchApplicationContentCount := 4
  branchFinancialReportYears := 2
  branchFinancialYearsSufficient := fun n => decide (2 ≤ n)
  branchLicenseIssuedOnApproval := true
  branchRegistrationRequiresLicense := true
  branchRegistrationAllowed := fun licensed => licensed
  companyLawAppliesToSplitMerger := true
  regulatorApprovalRequired := true
  splitMergerAllowed := fun companyLaw regulator => companyLaw && regulator
  licenseUseLawfulRequired := true
  licenseProhibitionCount := 5
  forgeryProhibited := true
  alterationProhibited := true
  transferProhibited := true
  leasingProhibited := true
  lendingProhibited := true
  licenseUseAllowed := fun lawful => lawful
  settlementDeadlineHonored := true
  billHoldingProhibited := true
  illegalReturnProhibited := true
  settlementDeadlinePublished := true
  settlementOnTime := fun actual deadline => decide (actual ≤ deadline)
  bondIssueApprovalRequired := true
  overseasBorrowingApprovalRequired := true
  financingAllowed := fun approved => approved
  autonomousBankChoice := true
  maxBasicAccounts := 1
  basicAccountAllowed := fun n => decide (n ≤ 1)
  individualNameStorageProhibited := true
  businessHoursAnnounced := true
  operateWithinAnnouncedHours := true
  arbitraryClosureProhibited := true
  arbitraryShorteningProhibited := true
  hoursSatisfied := fun actual announced => decide (announced ≤ actual)
  staffComplianceRequired := true
  staffProhibitionCount := 5
  briberyProhibited := true
  misappropriationProhibited := true
  favoritismLendingProhibited := true
  outsideEmploymentProhibited := true
  otherViolationProhibited := true
  secretTypeCount := 2
  nonDisclosureRequired := true
  stateSecretProtected := true
  commercialSecretProtected := true

@[legal_model] def statuteModel : LegalModel OperationsJudgments :=
  ⟨{ source := statuteText, methods := [.literal, .systematic]
     conclusion := "设立商业银行须提交申请书、可行性研究报告及监管机构规定的其他文件；经批准颁发经营许可证并凭以登记；经营许可证禁止伪造、变造、转让、出租、出借；结算业务应按期兑现且不得压单、压票或违规退票；基本账户仅限一个；营业时间应公告且不得擅自停业或缩短。"
     scopeNote := "仅建模第 7、14、15、16、20、21、25、26、44、45、48、49、52、53 条的程序、期限与禁止行为结构；具体申请材料是否齐备、期限是否遵守等事实由主管机关认定。"
     supporting := [⟨majorShareholderSource, .relatedProvision,
       "第15条第5项要求提交持有注册资本百分之五以上股东的资信证明和有关资料；本模型按持有的注册资本额与注册资本总额的同单位口径计算该门槛。"⟩]
     assumptions := ["majorShareholderDisclosureTrigger 的两个参数同单位且均以注册资本计：第一个参数是该股东持有的注册资本额，第二个参数是注册资本总额。注册资本总额为零不能形成比例，输出 none（未定），不判为达标。"]
     externalFacts := ["申请人提交的材料是否齐备且符合规定、拟任董事与高级管理人员的资格、股东持有的注册资本额与注册资本总额、结算业务的实际期限与营业时间执行情况、工作人员行为是否构成禁止情形。"] },
   moduleJudgments⟩

/-! ## 第 7 条：贷前资信审查、担保与按期收回 -/

theorem credit_review_required : moduleJudgments.creditReviewRequired = true := rfl

theorem guarantee_and_repayment_protected :
    moduleJudgments.guaranteeRequired = true ∧
    moduleJudgments.repaymentProtected = true := by decide

theorem article7_obligations :
    moduleJudgments.creditReviewRequired = true ∧
    moduleJudgments.guaranteeRequired = true ∧
    moduleJudgments.repaymentProtected = true := by decide

/-! ## 第 14 条：设立申请文件与申请书内容 -/

theorem establishment_application_docs : moduleJudgments.establishmentApplicationDocCount = 3 := rfl
theorem application_content_count : moduleJudgments.applicationContentCount = 4 := rfl

theorem application_content_sufficient_iff (n : Nat) :
    moduleJudgments.applicationContentSufficient n = true ↔ 4 ≤ n := by
  simp [moduleJudgments]

theorem application_content_boundary :
    moduleJudgments.applicationContentSufficient 4 = true ∧
    moduleJudgments.applicationContentSufficient 3 = false := by
  decide

theorem article14_reports_required :
    moduleJudgments.feasibilityReportRequired = true ∧
    moduleJudgments.otherDocumentsRequired = true := by
  decide

/-! ## 第 15 条：正式申请材料与百分之五以上股东披露 -/

theorem formal_application_required : moduleJudgments.formalApplicationRequired = true := rfl
theorem formal_application_docs : moduleJudgments.formalApplicationDocCount = 8 := rfl
theorem major_shareholder_percent_value : moduleJudgments.majorShareholderPercent = 5 := rfl

/-- 在注册资本为正的有效输入上，持有额达到注册资本总额的 5%（含本数）即触发。 -/
theorem major_shareholder_trigger_iff (holding registeredCapital : Nat)
    (hcapital : 0 < registeredCapital) :
    moduleJudgments.majorShareholderDisclosureTrigger holding registeredCapital = some true ↔
      5 * registeredCapital ≤ 100 * holding := by
  have hne : registeredCapital ≠ 0 := Nat.ne_of_gt hcapital
  simp [moduleJudgments, hne]

/-- 在注册资本为正的有效输入上，未达到 5% 时明确返回 some false。 -/
theorem major_shareholder_trigger_false_iff (holding registeredCapital : Nat)
    (hcapital : 0 < registeredCapital) :
    moduleJudgments.majorShareholderDisclosureTrigger holding registeredCapital = some false ↔
      ¬ 5 * registeredCapital ≤ 100 * holding := by
  have hne : registeredCapital ≠ 0 := Nat.ne_of_gt hcapital
  simp [moduleJudgments, hne]

/-- 注册资本总额为零时不能形成持股比例：入口返回 none（未定），不判为达标。 -/
theorem major_shareholder_trigger_zero_denominator (holding : Nat) :
    moduleJudgments.majorShareholderDisclosureTrigger holding 0 = none := by
  simp [moduleJudgments]

theorem major_shareholder_trigger_zero_denominator_not_true (holding : Nat) :
    moduleJudgments.majorShareholderDisclosureTrigger holding 0 ≠ some true := by
  rw [major_shareholder_trigger_zero_denominator]
  decide

theorem major_shareholder_trigger_monotone (a b registeredCapital : Nat)
    (hcapital : 0 < registeredCapital) (h : a ≤ b)
    (ha : moduleJudgments.majorShareholderDisclosureTrigger a registeredCapital = some true) :
    moduleJudgments.majorShareholderDisclosureTrigger b registeredCapital = some true := by
  have h1 : 5 * registeredCapital ≤ 100 * a :=
    (major_shareholder_trigger_iff a registeredCapital hcapital).1 ha
  exact (major_shareholder_trigger_iff b registeredCapital hcapital).2
    (Nat.le_trans h1 (Nat.mul_le_mul_left 100 h))

/-- 有效输入边界：5/100 含本数达标，4/100 与 5/101 未达标；零分母 0/0、5/0 均未定。 -/
theorem major_shareholder_boundary :
    moduleJudgments.majorShareholderDisclosureTrigger 5 100 = some true ∧
    moduleJudgments.majorShareholderDisclosureTrigger 4 100 = some false ∧
    moduleJudgments.majorShareholderDisclosureTrigger 5 101 = some false ∧
    moduleJudgments.majorShareholderDisclosureTrigger 0 100 = some false ∧
    moduleJudgments.majorShareholderDisclosureTrigger 0 0 = none ∧
    moduleJudgments.majorShareholderDisclosureTrigger 5 0 = none := by
  decide

/-! ## 第 16 条：经营许可证与登记链条 -/

theorem license_issued_on_approval : moduleJudgments.licenseIssuedOnApproval = true := rfl

theorem registration_allowed_iff (licensed : Bool) :
    moduleJudgments.registrationAllowed licensed = true ↔ licensed = true := by
  cases licensed <;> decide

theorem article16_license_chain :
    moduleJudgments.licenseIssuedOnApproval = true ∧
    moduleJudgments.registrationRequiresLicense = true ∧
    moduleJudgments.registrationAllowed true = true := by
  decide

/-! ## 第 20 条：分支机构申请材料与最近二年财务会计报告 -/

theorem branch_application_docs : moduleJudgments.branchApplicationDocCount = 6 := rfl
theorem branch_application_content_count : moduleJudgments.branchApplicationContentCount = 4 := rfl
theorem branch_financial_report_years : moduleJudgments.branchFinancialReportYears = 2 := rfl

theorem branch_financial_years_iff (n : Nat) :
    moduleJudgments.branchFinancialYearsSufficient n = true ↔ 2 ≤ n := by
  simp [moduleJudgments]

theorem branch_financial_years_boundary :
    moduleJudgments.branchFinancialYearsSufficient 2 = true ∧
    moduleJudgments.branchFinancialYearsSufficient 1 = false := by
  decide

/-! ## 第 21 条：分支机构许可证与登记 -/

theorem branch_license_issued_on_approval : moduleJudgments.branchLicenseIssuedOnApproval = true := rfl

theorem branch_registration_allowed_iff (licensed : Bool) :
    moduleJudgments.branchRegistrationAllowed licensed = true ↔ licensed = true := by
  cases licensed <;> decide

theorem article21_branch_license_chain :
    moduleJudgments.branchLicenseIssuedOnApproval = true ∧
    moduleJudgments.branchRegistrationRequiresLicense = true := by
  decide

/-! ## 第 25 条：分立、合并的公司法适用与监管审批 -/

theorem article25_requirements :
    moduleJudgments.companyLawAppliesToSplitMerger = true ∧
    moduleJudgments.regulatorApprovalRequired = true := by
  decide

theorem split_merger_allowed_iff (companyLaw regulator : Bool) :
    moduleJudgments.splitMergerAllowed companyLaw regulator = true ↔
      (companyLaw = true ∧ regulator = true) := by
  cases companyLaw <;> cases regulator <;> decide

theorem split_merger_boundary_witness :
    moduleJudgments.splitMergerAllowed true false = false ∧
    moduleJudgments.splitMergerAllowed false true = false ∧
    moduleJudgments.splitMergerAllowed true true = true := by
  decide

/-! ## 第 26 条：经营许可证使用与五项禁止行为 -/

theorem license_prohibition_count : moduleJudgments.licenseProhibitionCount = 5 := rfl

theorem license_prohibitions_all :
    moduleJudgments.forgeryProhibited = true ∧
    moduleJudgments.alterationProhibited = true ∧
    moduleJudgments.transferProhibited = true ∧
    moduleJudgments.leasingProhibited = true ∧
    moduleJudgments.lendingProhibited = true := by
  decide

theorem license_use_allowed_iff (lawful : Bool) :
    moduleJudgments.licenseUseAllowed lawful = true ↔ lawful = true := by
  cases lawful <;> decide

theorem article26_use_requirements :
    moduleJudgments.licenseUseLawfulRequired = true ∧
    moduleJudgments.licenseProhibitionCount = 5 := by
  decide

/-! ## 第 44 条：结算业务按期兑现与禁止压单压票退票 -/

theorem settlement_on_time_iff (actual deadline : Nat) :
    moduleJudgments.settlementOnTime actual deadline = true ↔ actual ≤ deadline := by
  simp [moduleJudgments]

theorem settlement_on_time_monotone (a a' deadline : Nat) (h : a' ≤ a)
    (ha : moduleJudgments.settlementOnTime a deadline = true) :
    moduleJudgments.settlementOnTime a' deadline = true := by
  have h1 : a ≤ deadline := (settlement_on_time_iff a deadline).1 ha
  exact (settlement_on_time_iff a' deadline).2 (Nat.le_trans h h1)

theorem settlement_on_time_boundary :
    moduleJudgments.settlementOnTime 10 10 = true ∧
    moduleJudgments.settlementOnTime 11 10 = false ∧
    moduleJudgments.settlementOnTime 9 10 = true := by
  decide

theorem settlement_conduct_requirements :
    moduleJudgments.settlementDeadlineHonored = true ∧
    moduleJudgments.billHoldingProhibited = true ∧
    moduleJudgments.illegalReturnProhibited = true := by
  decide

theorem settlement_deadline_rules_published : moduleJudgments.settlementDeadlinePublished = true := rfl

/-! ## 第 45 条：金融债券发行与境外借款审批 -/

theorem financing_approval_required :
    moduleJudgments.bondIssueApprovalRequired = true ∧
    moduleJudgments.overseasBorrowingApprovalRequired = true := by
  decide

theorem financing_allowed_iff (approved : Bool) :
    moduleJudgments.financingAllowed approved = true ↔ approved = true := by
  cases approved <;> decide

/-! ## 第 48 条：基本账户唯一与禁止以个人名义存储单位资金 -/

theorem max_basic_accounts_value : moduleJudgments.maxBasicAccounts = 1 := rfl

theorem basic_account_allowed_iff (n : Nat) :
    moduleJudgments.basicAccountAllowed n = true ↔ n ≤ 1 := by
  simp [moduleJudgments]

theorem basic_account_boundary :
    moduleJudgments.basicAccountAllowed 0 = true ∧
    moduleJudgments.basicAccountAllowed 1 = true ∧
    moduleJudgments.basicAccountAllowed 2 = false := by
  decide

theorem article48_requirements :
    moduleJudgments.autonomousBankChoice = true ∧
    moduleJudgments.individualNameStorageProhibited = true := by
  decide

/-! ## 第 49 条：营业时间公告与不得擅自停业、缩短营业时间 -/

theorem hours_satisfied_iff (actual announced : Nat) :
    moduleJudgments.hoursSatisfied actual announced = true ↔ announced ≤ actual := by
  simp [moduleJudgments]

theorem hours_satisfied_boundary :
    moduleJudgments.hoursSatisfied 9 9 = true ∧
    moduleJudgments.hoursSatisfied 10 9 = true ∧
    moduleJudgments.hoursSatisfied 8 9 = false := by
  decide

theorem hours_satisfied_monotone (a a' announced : Nat) (h : a ≤ a')
    (ha : moduleJudgments.hoursSatisfied a announced = true) :
    moduleJudgments.hoursSatisfied a' announced = true := by
  have h1 : announced ≤ a := (hours_satisfied_iff a announced).1 ha
  exact (hours_satisfied_iff a' announced).2 (Nat.le_trans h1 h)

theorem business_hours_requirements :
    moduleJudgments.businessHoursAnnounced = true ∧
    moduleJudgments.operateWithinAnnouncedHours = true ∧
    moduleJudgments.arbitraryClosureProhibited = true ∧
    moduleJudgments.arbitraryShorteningProhibited = true := by
  decide

/-! ## 第 52 条：工作人员五项禁止行为 -/

theorem staff_prohibition_count : moduleJudgments.staffProhibitionCount = 5 := rfl

theorem article52_prohibitions_all :
    moduleJudgments.briberyProhibited = true ∧
    moduleJudgments.misappropriationProhibited = true ∧
    moduleJudgments.favoritismLendingProhibited = true ∧
    moduleJudgments.outsideEmploymentProhibited = true ∧
    moduleJudgments.otherViolationProhibited = true := by
  decide

theorem staff_compliance_required : moduleJudgments.staffComplianceRequired = true := rfl

theorem article52_conjunction :
    moduleJudgments.staffComplianceRequired = true ∧
    moduleJudgments.staffProhibitionCount = 5 := by
  decide

/-! ## 第 53 条：任职期间知悉秘密的保密义务 -/

theorem secret_type_count : moduleJudgments.secretTypeCount = 2 := rfl

theorem article53_secret_protection :
    moduleJudgments.stateSecretProtected = true ∧
    moduleJudgments.commercialSecretProtected = true := by
  decide

theorem non_disclosure_required : moduleJudgments.nonDisclosureRequired = true := rfl

end CnLaw.Semantics.CommercialBankOperations
