import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LawSource
import CnLaw.Semantics.Economic.FinancialRegulation.BranchLicensing
import CnLaw.Semantics.CivilCommercial.CommercialBank.CustomerBusiness

/-!
# 《中华人民共和国商业银行法》许可业务与营业规则（非重叠增量）

本模块只保留主干第一批模块未深度覆盖的条文与款、项，核验第 7、20、25、26、44、45、52 条：
贷前审查、担保与按期收回；分支机构申请材料六项与最近二年财务会计报告；分立、合并适用公司法
并须监管审批；经营许可证五项禁止行为；结算按期兑现与禁止压单压票违规退票；金融债券发行与
境外借款审批；工作人员五项禁止行为。

显式 `import` 既有模块并登记差异增量：
- 第 20 条：主干 `BranchLicensing` 核验第 20 条第(5)项营业场所、安全防范措施与设施资料；
  本模块增量核验第 20 条六项申请材料总数与第(2)项“最近二年的财务会计报告”年限门槛。
- 第 52 条：主干 `CustomerBusiness` 核验第 52 条第(3)项徇私向亲属朋友放贷或担保；
  本模块增量核验第 52 条五项工作人员禁止行为（含第(1)(2)(4)(5)项）的完整列项。
- 第 14、15、16、21、48、49、53 条已由主干 `Establishment`、`BranchLicensing`、
  `CustomerBusiness` 深度核验，本模块不再建模、不再登记，避免重复证明同一结论。
- 第 36 条担保例外由主干 `LendingChecks` 核验；第 73 条第 2 款、第 79 条罚款幅度由
  `CommercialBankFines` 核验，本模块均不重复。

所有事实认定（申请材料是否齐备、是否符合规定期限、是否存在正当理由等）由主管机关认定，
不在本模块数值结论范围内。
-/

namespace CnLaw.Semantics.CommercialBankOperations

open CnLaw CnLaw.LawSource CnLaw.LegalModel

@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_03_008", "2015-10-01", ArticleId.ordinary 44, "0"⟩
  quotation := "商业银行办理票据承兑、汇兑、委托收款等结算业务，应当按照规定的期限兑现，收付入账，不得压单、压票或者违反规定退票。有关兑现、收付入账期限的规定应当公布。"

@[legal_model] structure OperationsJudgments where
  -- 第 7 条
  creditReviewRequired : Bool
  guaranteeRequired : Bool
  repaymentProtected : Bool
  -- 第 20 条
  branchApplicationDocCount : Nat
  branchFinancialReportYears : Nat
  branchFinancialYearsSufficient : Nat → Bool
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
  -- 第 52 条
  staffComplianceRequired : Bool
  staffProhibitionCount : Nat
  briberyProhibited : Bool
  misappropriationProhibited : Bool
  favoritismLendingProhibited : Bool
  outsideEmploymentProhibited : Bool
  otherViolationProhibited : Bool

@[legal_model] def moduleJudgments : OperationsJudgments where
  creditReviewRequired := true
  guaranteeRequired := true
  repaymentProtected := true
  branchApplicationDocCount := 6
  branchFinancialReportYears := 2
  branchFinancialYearsSufficient := fun n => decide (2 ≤ n)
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
  staffComplianceRequired := true
  staffProhibitionCount := 5
  briberyProhibited := true
  misappropriationProhibited := true
  favoritismLendingProhibited := true
  outsideEmploymentProhibited := true
  otherViolationProhibited := true

@[legal_model] def statuteModel : LegalModel OperationsJudgments :=
  ⟨{ source := statuteText, methods := [.literal, .systematic]
     conclusion := "设立分支机构须提交六项文件资料，其中包含最近二年财务会计报告；分立合并适用公司法并经监管审批；经营许可证禁止伪造、变造、转让、出租、出借；结算业务应按期兑现且不得压单、压票或违规退票；发行金融债券或境外借款须报批；工作人员五项禁止行为须遵守。"
     scopeNote := "仅建模第 7、20、25、26、44、45、52 条的非重叠增量：第 20 条六项材料及二年财务会计报告（既有 BranchLicensing 核第(5)项设施资料）；第 52 条五项工作人员禁止（既有 CustomerBusiness 核第(3)项徇私放贷）。第 14、15、16、21、48、49、53 条及其他既有模块已覆盖者不重复。"
     externalFacts := ["申请人提交的材料是否齐备且符合规定、财务会计报告年度是否满足最近二年、分支机构申请其他实质条件、结算业务的实际期限与营业时间执行情况、工作人员行为是否构成禁止情形。"] },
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

/-! ## 第 20 条：分支机构申请材料六项与最近二年财务会计报告 -/

theorem branch_application_docs : moduleJudgments.branchApplicationDocCount = 6 := rfl
theorem branch_financial_report_years : moduleJudgments.branchFinancialReportYears = 2 := rfl

theorem branch_financial_years_iff (n : Nat) :
    moduleJudgments.branchFinancialYearsSufficient n = true ↔ 2 ≤ n := by
  simp [moduleJudgments]

theorem branch_financial_years_boundary :
    moduleJudgments.branchFinancialYearsSufficient 2 = true ∧
    moduleJudgments.branchFinancialYearsSufficient 1 = false := by
  decide

theorem article20_documents_and_reports :
    moduleJudgments.branchApplicationDocCount = 6 ∧
    moduleJudgments.branchFinancialReportYears = 2 := by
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

end CnLaw.Semantics.CommercialBankOperations
