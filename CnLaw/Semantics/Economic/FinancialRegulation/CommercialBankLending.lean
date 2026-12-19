import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LawSource

/-!
# 《中华人民共和国商业银行法》第四章：贷款审慎规则、担保与资产负债比例

本模块形式化第 35、36、37、38、39、40、41、42、43、46 条的核心结构：
贷款三查与审贷分离、担保原则及其信用贷款例外、书面合同必备事项、
贷款利率上下限、资本充足率百分之八、流动性比例百分之二十五、同一借款人
贷款余额不超过资本余额百分之十、关联人信用贷款禁止、担保贷款条件不得优于
同类借款人、强令贷款拒绝权、抵质押物取得后二年内处分、禁止投资范围与
同业拆借资金用途限制。事实认定（借款人资信、担保物价值、关系人身份）
由商业银行或主管机关核定，不在本模块计算范围。
-/

namespace CnLaw.Semantics.CommercialBankLending

open CnLaw CnLaw.LawSource CnLaw.LegalModel

@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_03_008", "2015-10-01", ArticleId.ordinary 39, "0"⟩
  quotation := "商业银行贷款，应当遵守下列资产负债比例管理的规定：（一）资本充足率不得低于百分之八；（二）流动性资产余额与流动性负债余额的比例不得低于百分之二十五；（三）对同一借款人的贷款余额与商业银行资本余额的比例不得超过百分之十；（四）国务院银行业监督管理机构对资产负债比例管理的其他规定。本法施行前设立的商业银行，在本法施行后，其资产负债比例不符合前款规定的，应当在一定的期限内符合前款规定。具体办法由国务院规定。"

@[legal_model] structure LendingJudgments where
  reviewFieldCount : Nat
  separatedReview : Bool
  approvalAllowed : Nat → Nat → Bool
  creditExemptionAllowed : Bool → Bool → Bool → Bool
  guaranteeRequired : Bool → Bool → Bool → Bool
  creditExemptionActual : Bool → Bool → Bool → Bool → Bool
  contractTermCount : Nat
  rateBounded : Bool
  loanRateOk : Nat → Nat → Nat → Bool
  capitalAdequate : Nat → Nat → Bool
  liquidityOk : Nat → Nat → Bool
  singleBorrowerOk : Nat → Nat → Bool
  ratioItemCount : Nat
  relatedCreditLoanAllowed : Bool
  relatedSecuredNotBetter : Nat → Nat → Bool
  relatedCategoryCount : Nat
  coercionRefusal : Bool
  disposalWithin : Nat → Nat → Bool
  disposalYears : Nat
  prohibitedInvestmentCount : Nat
  interbankFixedAssetLoan : Bool
  interbankInvestment : Bool
  interbankPermittedUseCount : Nat
  bondApprovalRequired : Bool

@[legal_model] def moduleJudgments : LendingJudgments where
  reviewFieldCount := 3
  separatedReview := true
  approvalAllowed := fun reviewer approver => decide (reviewer ≠ approver)
  creditExemptionAllowed := fun reviewed creditGood repayableConfirmed =>
    reviewed && creditGood && repayableConfirmed
  guaranteeRequired := fun reviewed creditGood repayableConfirmed =>
    !(reviewed && creditGood && repayableConfirmed)
  creditExemptionActual := fun reviewed creditGood repayableConfirmed actuallyNoGuarantee =>
    reviewed && creditGood && repayableConfirmed && actuallyNoGuarantee
  contractTermCount := 8
  rateBounded := true
  loanRateOk := fun lower upper r => decide (lower ≤ r ∧ r ≤ upper)
  capitalAdequate := fun capital risk => decide (0 < risk ∧ risk * 8 ≤ capital * 100)
  liquidityOk := fun liquidAssets liquidLiab =>
    decide (0 < liquidLiab ∧ liquidLiab * 25 ≤ liquidAssets * 100)
  singleBorrowerOk := fun loan capital => decide (0 < capital ∧ loan * 100 ≤ capital * 10)
  ratioItemCount := 4
  relatedCreditLoanAllowed := false
  relatedSecuredNotBetter := fun relatedTerms otherTerms => decide (otherTerms ≤ relatedTerms)
  relatedCategoryCount := 2
  coercionRefusal := true
  disposalWithin := fun acquiredYear disposalYear =>
    decide (acquiredYear ≤ disposalYear ∧ disposalYear ≤ acquiredYear + 2)
  disposalYears := 2
  prohibitedInvestmentCount := 4
  interbankFixedAssetLoan := false
  interbankInvestment := false
  interbankPermittedUseCount := 3
  bondApprovalRequired := true

@[legal_model] def statuteModel : LegalModel LendingJudgments :=
  ⟨{ source := statuteText, methods := [.literal, .systematic]
     conclusion := "贷款须遵守资本充足率不低于百分之八、流动性比例不低于百分之二十五、同一借款人贷款余额不超过资本余额百分之十等比例规定；关联人禁止信用贷款，担保贷款条件不得优于同类借款人。"
     scopeNote := "仅建模第 35、36、37、38、39、40、41、42、43、46 条的贷款规则结构；具体比率分子分母与事实认定由外部核定。信用贷款例外要求经审查评估、资信良好且确能偿还三项条件同时成立；允许免保与实际免保分开表达。抵质押物处分期限以取得日为起点、以年为单位，分母为零的比例与早于取得日的处分均不认定为满足。"
     externalFacts := ["借款人资信、审查评估结果与是否确能偿还、担保物评估、资本余额与风险加权资产口径、流动性资产与负债口径、关系人身份与贷款条件可比性、抵质押物取得日与处分日及其时间单位（年）。"] },
   moduleJudgments⟩

/-! ## 第 35 条：贷前审查与审贷分离 -/

theorem review_three_fields : moduleJudgments.reviewFieldCount = 3 := rfl
theorem review_separation_required : moduleJudgments.separatedReview = true := rfl

theorem approval_allowed_iff (reviewer approver : Nat) :
    moduleJudgments.approvalAllowed reviewer approver = true ↔ reviewer ≠ approver := by
  simp [moduleJudgments]

theorem same_person_cannot_approve (n : Nat) :
    moduleJudgments.approvalAllowed n n = false := by
  simp [moduleJudgments]

theorem different_person_may_approve (a b : Nat) (h : a ≠ b) :
    moduleJudgments.approvalAllowed a b = true := by
  exact (approval_allowed_iff a b).2 h

/-! ## 第 36 条：担保原则与信用贷款例外 -/

theorem credit_exemption_allowed_iff (reviewed creditGood repayableConfirmed : Bool) :
    moduleJudgments.creditExemptionAllowed reviewed creditGood repayableConfirmed = true ↔
      reviewed = true ∧ creditGood = true ∧ repayableConfirmed = true := by
  cases reviewed <;> cases creditGood <;> cases repayableConfirmed <;> decide

theorem guarantee_required_iff (reviewed creditGood repayableConfirmed : Bool) :
    moduleJudgments.guaranteeRequired reviewed creditGood repayableConfirmed = true ↔
      ¬ (reviewed = true ∧ creditGood = true ∧ repayableConfirmed = true) := by
  cases reviewed <;> cases creditGood <;> cases repayableConfirmed <;> decide

theorem guarantee_required_when_not_reviewed :
    moduleJudgments.guaranteeRequired false true true = true := rfl

theorem guarantee_required_when_not_credit_good :
    moduleJudgments.guaranteeRequired true false true = true := rfl

theorem guarantee_required_when_repayment_not_confirmed :
    moduleJudgments.guaranteeRequired true true false = true := rfl

theorem guarantee_not_required_when_exemption_conditions_met :
    moduleJudgments.guaranteeRequired true true true = false := rfl

theorem guarantee_requirement_total (reviewed creditGood repayableConfirmed : Bool) :
    moduleJudgments.guaranteeRequired reviewed creditGood repayableConfirmed = true ∨
    moduleJudgments.guaranteeRequired reviewed creditGood repayableConfirmed = false := by
  cases reviewed <;> cases creditGood <;> cases repayableConfirmed <;> decide

/-- 允许免保而贷款仍实际提供担保时，实际免保并未发生。 -/
theorem credit_exemption_actual_iff
    (reviewed creditGood repayableConfirmed actuallyNoGuarantee : Bool) :
    moduleJudgments.creditExemptionActual reviewed creditGood repayableConfirmed
        actuallyNoGuarantee = true ↔
      reviewed = true ∧ creditGood = true ∧ repayableConfirmed = true ∧
        actuallyNoGuarantee = true := by
  cases reviewed <;> cases creditGood <;> cases repayableConfirmed <;>
    cases actuallyNoGuarantee <;> decide

theorem credit_exemption_requires_review_and_repayment
    (reviewed creditGood repayableConfirmed : Bool)
    (h : moduleJudgments.creditExemptionAllowed reviewed creditGood repayableConfirmed = true) :
    reviewed = true ∧ creditGood = true ∧ repayableConfirmed = true :=
  (credit_exemption_allowed_iff reviewed creditGood repayableConfirmed).1 h

/-- 仅资信良好，即使已经审查，未确认确能偿还也不能推出允许免保。 -/
theorem credit_good_alone_does_not_imply_exemption :
    moduleJudgments.creditExemptionAllowed false true false = false ∧
    moduleJudgments.creditExemptionAllowed true true false = false := by decide

theorem exemption_allowed_not_actual_when_guarantee_taken :
    moduleJudgments.creditExemptionAllowed true true true = true ∧
    moduleJudgments.creditExemptionActual true true true false = false := by decide

theorem credit_exemption_actual_implies_allowed
    (reviewed creditGood repayableConfirmed actuallyNoGuarantee : Bool)
    (h : moduleJudgments.creditExemptionActual reviewed creditGood repayableConfirmed
        actuallyNoGuarantee = true) :
    moduleJudgments.creditExemptionAllowed reviewed creditGood repayableConfirmed = true := by
  have h' := (credit_exemption_actual_iff reviewed creditGood repayableConfirmed
    actuallyNoGuarantee).1 h
  exact (credit_exemption_allowed_iff reviewed creditGood repayableConfirmed).2
    ⟨h'.1, h'.2.1, h'.2.2.1⟩

/-! ## 第 37 条：书面合同必备事项 -/

theorem contract_eight_terms : moduleJudgments.contractTermCount = 8 := rfl
theorem contract_terms_positive : 0 < moduleJudgments.contractTermCount := by decide

/-! ## 第 38 条：贷款利率上下限 -/

theorem loan_rate_bounded : moduleJudgments.rateBounded = true := rfl

theorem loan_rate_ok_iff (lower upper r : Nat) :
    moduleJudgments.loanRateOk lower upper r = true ↔ (lower ≤ r ∧ r ≤ upper) := by
  simp [moduleJudgments]

theorem loan_rate_witnesses :
    moduleJudgments.loanRateOk 10 20 10 = true ∧
    moduleJudgments.loanRateOk 10 20 20 = true ∧
    moduleJudgments.loanRateOk 10 20 9 = false ∧
    moduleJudgments.loanRateOk 10 20 21 = false := by
  decide

/-! ## 第 39 条：三项资产负债比例 -/

theorem capital_adequate_iff (capital risk : Nat) :
    moduleJudgments.capitalAdequate capital risk = true ↔
      0 < risk ∧ risk * 8 ≤ capital * 100 := by
  simp [moduleJudgments]

theorem capital_denominator_zero_undetermined :
    moduleJudgments.capitalAdequate 0 0 = false ∧
    moduleJudgments.capitalAdequate 100 0 = false := by decide

theorem capital_boundary_witnesses :
    moduleJudgments.capitalAdequate 80 1000 = true ∧
    moduleJudgments.capitalAdequate 79 1000 = false := by
  decide

theorem capital_monotone_capital (capital risk capital' : Nat) (h : capital ≤ capital')
    (hok : moduleJudgments.capitalAdequate capital risk = true) :
    moduleJudgments.capitalAdequate capital' risk = true := by
  have h1 := (capital_adequate_iff capital risk).1 hok
  exact (capital_adequate_iff capital' risk).2 ⟨h1.1, by omega⟩

theorem capital_adverse_risk (capital risk risk' : Nat) (h : risk ≤ risk') (hpos : 0 < risk)
    (hok : moduleJudgments.capitalAdequate capital risk' = true) :
    moduleJudgments.capitalAdequate capital risk = true := by
  have h1 := (capital_adequate_iff capital risk').1 hok
  exact (capital_adequate_iff capital risk).2 ⟨hpos, by omega⟩

theorem liquidity_ok_iff (assets liab : Nat) :
    moduleJudgments.liquidityOk assets liab = true ↔
      0 < liab ∧ liab * 25 ≤ assets * 100 := by
  simp [moduleJudgments]

theorem liquidity_denominator_zero_undetermined :
    moduleJudgments.liquidityOk 0 0 = false ∧
    moduleJudgments.liquidityOk 100 0 = false := by decide

theorem liquidity_boundary_witnesses :
    moduleJudgments.liquidityOk 25 100 = true ∧
    moduleJudgments.liquidityOk 24 100 = false := by
  decide

theorem liquidity_monotone_assets (assets liab assets' : Nat) (h : assets ≤ assets')
    (hok : moduleJudgments.liquidityOk assets liab = true) :
    moduleJudgments.liquidityOk assets' liab = true := by
  have h1 := (liquidity_ok_iff assets liab).1 hok
  exact (liquidity_ok_iff assets' liab).2 ⟨h1.1, by omega⟩

theorem single_borrower_ok_iff (loan capital : Nat) :
    moduleJudgments.singleBorrowerOk loan capital = true ↔
      0 < capital ∧ loan * 100 ≤ capital * 10 := by
  simp [moduleJudgments]

theorem single_borrower_denominator_zero_undetermined :
    moduleJudgments.singleBorrowerOk 0 0 = false ∧
    moduleJudgments.singleBorrowerOk 10 0 = false := by decide

theorem single_borrower_boundary_witnesses :
    moduleJudgments.singleBorrowerOk 10 100 = true ∧
    moduleJudgments.singleBorrowerOk 11 100 = false := by
  decide

theorem single_borrower_monotone_capital (loan capital capital' : Nat) (h : capital ≤ capital')
    (hok : moduleJudgments.singleBorrowerOk loan capital = true) :
    moduleJudgments.singleBorrowerOk loan capital' = true := by
  have h1 := (single_borrower_ok_iff loan capital).1 hok
  have hpos : 0 < capital' := Nat.lt_of_lt_of_le h1.1 h
  exact (single_borrower_ok_iff loan capital').2 ⟨hpos, by omega⟩

theorem single_borrower_adverse_loan (capital loan loan' : Nat) (h : loan ≤ loan')
    (hok : moduleJudgments.singleBorrowerOk loan' capital = true) :
    moduleJudgments.singleBorrowerOk loan capital = true := by
  have h1 := (single_borrower_ok_iff loan' capital).1 hok
  exact (single_borrower_ok_iff loan capital).2 ⟨h1.1, by omega⟩

theorem four_ratio_items : moduleJudgments.ratioItemCount = 4 := rfl

/-! ## 第 40 条：关系人与关联担保条件 -/

theorem related_credit_loan_forbidden :
    moduleJudgments.relatedCreditLoanAllowed = false := rfl

theorem related_category_two : moduleJudgments.relatedCategoryCount = 2 := rfl

theorem related_secured_ok_iff (relatedTerms otherTerms : Nat) :
    moduleJudgments.relatedSecuredNotBetter relatedTerms otherTerms = true ↔ otherTerms ≤ relatedTerms := by
  simp [moduleJudgments]

theorem related_secured_equal_terms_ok (t : Nat) :
    moduleJudgments.relatedSecuredNotBetter t t = true := by
  exact (related_secured_ok_iff t t).2 (Nat.le_refl _)

theorem related_secured_better_rejected (relatedTerms otherTerms : Nat)
    (h : relatedTerms < otherTerms) :
    moduleJudgments.relatedSecuredNotBetter relatedTerms otherTerms = false := by
  have hn : ¬ otherTerms ≤ relatedTerms := Nat.not_le.mpr h
  simp [moduleJudgments, hn]

/-! ## 第 41 条、第 43 条、第 46 条：拒绝强令、禁止投资与同业拆借 -/

theorem coercion_refusal_right : moduleJudgments.coercionRefusal = true := rfl

theorem prohibited_investment_four : moduleJudgments.prohibitedInvestmentCount = 4 := rfl

theorem interbank_fixed_asset_loan_forbidden :
    moduleJudgments.interbankFixedAssetLoan = false := rfl

theorem interbank_investment_forbidden :
    moduleJudgments.interbankInvestment = false := rfl

theorem interbank_permitted_uses_three : moduleJudgments.interbankPermittedUseCount = 3 := rfl

theorem bond_issuance_approval : moduleJudgments.bondApprovalRequired = true := rfl

/-! ## 第 42 条：抵质押物二年内处分

处分期限以取得日为起点、以年为单位。处分时点必须不早于取得时点，且不晚于取得时点加二年。 -/

theorem disposal_years_value : moduleJudgments.disposalYears = 2 := rfl

theorem disposal_within_iff (acquiredYear disposalYear : Nat) :
    moduleJudgments.disposalWithin acquiredYear disposalYear = true ↔
      acquiredYear ≤ disposalYear ∧
        disposalYear ≤ acquiredYear + moduleJudgments.disposalYears := by
  simp [moduleJudgments]

theorem disposal_boundary_witnesses :
    moduleJudgments.disposalWithin 10 10 = true ∧
    moduleJudgments.disposalWithin 10 12 = true ∧
    moduleJudgments.disposalWithin 10 13 = false ∧
    moduleJudgments.disposalWithin 10 9 = false := by
  decide

theorem disposal_before_acquisition_rejected (acquiredYear disposalYear : Nat)
    (h : disposalYear < acquiredYear) :
    moduleJudgments.disposalWithin acquiredYear disposalYear = false := by
  have hn : ¬ acquiredYear ≤ disposalYear := Nat.not_le.mpr h
  simp [moduleJudgments, hn]

theorem disposal_within_monotone (acquiredYear disposalYear disposalYear' : Nat)
    (h : disposalYear' ≤ disposalYear) (hstart : acquiredYear ≤ disposalYear')
    (hok : moduleJudgments.disposalWithin acquiredYear disposalYear = true) :
    moduleJudgments.disposalWithin acquiredYear disposalYear' = true := by
  have h1 := (disposal_within_iff acquiredYear disposalYear).1 hok
  exact (disposal_within_iff acquiredYear disposalYear').2
    ⟨hstart, Nat.le_trans h h1.2⟩

end CnLaw.Semantics.CommercialBankLending
