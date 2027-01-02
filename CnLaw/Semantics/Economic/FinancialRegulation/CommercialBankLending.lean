import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LawSource
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.CivilCommercial.CommercialBank.LendingChecks

/-!
# 《中华人民共和国商业银行法》第四章：审慎比例、担保物处分与投资限制（非重叠增量）

本模块只保留主干第一批模块未深度覆盖的条文与款、项，形式化第 38、39、42、43、46 条：
贷款利率上下限；资本充足率百分之八、流动性比例百分之二十五、同一借款人贷款余额不超过
资本余额百分之十；抵质押物取得后二年内处分；禁止投资范围及“国家另有规定的除外”但书；
同业拆借资金用途限制。

显式 `import` 既有模块并登记差异增量：
- 第 42 条：主干 `LendingChecks` 核验第 42 条第 1 款、第 3 款（本息按期归还与信用贷款责任）；
  本模块增量核验第 42 条第 2 款抵押权、质权取得的不动产或股权“自取得之日起二年内予以处分”，
  并以 `CnLaw.Kernel.TimePeriod` 的公历日期 `Ymd` 精确计算周年届满日，不再按整年年份比较。
- 第 35、36、37、40、41 条已由主干 `LendingChecks` 深度核验，本模块不再建模、不再登记。
- 第 45 条金融债券发行与境外借款审批由本模块的 `CommercialBankOperations` 核验，本模块不重复。

事实认定（借款人资信、担保物价值、关系人身份、比率分子分母口径、实际取得与处分日期）
由商业银行或主管机关核定，不在本模块计算范围。
-/

namespace CnLaw.Semantics.CommercialBankLending

open CnLaw CnLaw.LawSource CnLaw.LegalModel
open CnLaw.TimePeriod

@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_03_008", "2015-10-01", ArticleId.ordinary 39, "0"⟩
  quotation := "商业银行贷款，应当遵守下列资产负债比例管理的规定：（一）资本充足率不得低于百分之八；（二）流动性资产余额与流动性负债余额的比例不得低于百分之二十五；（三）对同一借款人的贷款余额与商业银行资本余额的比例不得超过百分之十；（四）国务院银行业监督管理机构对资产负债比例管理的其他规定。本法施行前设立的商业银行，在本法施行后，其资产负债比例不符合前款规定的，应当在一定的期限内符合前款规定。具体办法由国务院规定。"

@[legal_model] structure LendingJudgments where
  rateBounded : Bool
  loanRateOk : Nat → Nat → Nat → Bool
  capitalAdequate : Nat → Nat → Bool
  liquidityOk : Nat → Nat → Bool
  singleBorrowerOk : Nat → Nat → Bool
  ratioItemCount : Nat
  /-- 第 42 条第 2 款：取得日与处分日均为公历日期，期限为自取得日起二年内。 -/
  disposalWithin : Ymd → Ymd → Bool
  disposalYears : Nat
  prohibitedInvestmentCount : Nat
  domesticTerritoryOnly : Bool
  trustInvestmentProhibited : Bool
  securitiesBusinessProhibited : Bool
  nonSelfUseRealEstateInvestmentProhibited : Bool
  nonBankFinancialEnterpriseInvestmentProhibited : Bool
  /-- 第 43 条但书：国家另有规定的除外。 -/
  stateSpecialRuleAllowed : Bool
  /-- 有国家特别规定时允许，否则受第 43 条禁止投资范围限制。 -/
  investmentPermitted : Bool → Bool
  interbankFixedAssetLoan : Bool
  interbankInvestment : Bool
  interbankPermittedUseCount : Nat

@[legal_model] def moduleJudgments : LendingJudgments where
  rateBounded := true
  loanRateOk := fun lower upper r => decide (lower ≤ r ∧ r ≤ upper)
  capitalAdequate := fun capital risk => decide (0 < risk ∧ risk * 8 ≤ capital * 100)
  liquidityOk := fun liquidAssets liquidLiab =>
    decide (0 < liquidLiab ∧ liquidLiab * 25 ≤ liquidAssets * 100)
  singleBorrowerOk := fun loan capital => decide (0 < capital ∧ loan * 100 ≤ capital * 10)
  ratioItemCount := 4
  disposalWithin := fun acquired disposal =>
    match Ymd.addYearsClamped? acquired 2 with
    | some deadline =>
      acquired.valid && disposal.valid && acquired.le disposal && disposal.le deadline
    | none => false
  disposalYears := 2
  prohibitedInvestmentCount := 4
  domesticTerritoryOnly := true
  trustInvestmentProhibited := true
  securitiesBusinessProhibited := true
  nonSelfUseRealEstateInvestmentProhibited := true
  nonBankFinancialEnterpriseInvestmentProhibited := true
  stateSpecialRuleAllowed := true
  investmentPermitted := fun stateSpecialRule => stateSpecialRule
  interbankFixedAssetLoan := false
  interbankInvestment := false
  interbankPermittedUseCount := 3

@[legal_model] def statuteModel : LegalModel LendingJudgments :=
  ⟨{ source := statuteText, methods := [.literal, .systematic]
     conclusion := "贷款须遵守资本充足率不低于百分之八、流动性比例不低于百分之二十五、同一借款人贷款余额不超过资本余额百分之十等比例规定；抵质押物应自取得之日起二年内处分；在境内不得从事信托投资和证券经营业务、不得向非自用不动产或者非银行金融机构和企业投资，但国家另有规定的除外；禁止利用拆入资金发放固定资产贷款或者用于投资。"
     scopeNote := "仅建模第 38、39、42、43、46 条的非重叠增量：第 42 条只核第 2 款担保物处分期限并以公历日期精确比较周年；第 43 条保留境内限制与国家另有规定除外但书。第 35、36、37、40、41 条由既有 LendingChecks 核验，第 45 条由本专题 Operations 核验，本模块不重复。"
     externalFacts := ["借款人资信、审查结果、资本余额与风险加权资产口径、流动性资产与负债口径、关系人身份与贷款条件可比性、抵质押物取得与处分的实际公历日期、国家另有规定的具体范围、同业拆借资金实际用途。"] },
   moduleJudgments⟩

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

/-! ## 第 39 条：三项资产负债比例（零分母判为不达标，不认定达标） -/

theorem capital_adequate_iff (capital risk : Nat) :
    moduleJudgments.capitalAdequate capital risk = true ↔
      0 < risk ∧ risk * 8 ≤ capital * 100 := by
  simp [moduleJudgments]

/-- 风险加权资产为零或资本为零时不认定达标（返回 false），不误判为合规。 -/
theorem capital_denominator_zero_not_adequate :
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

/-- 流动性负债为零时返回 false（不达标），不误判为合规。 -/
theorem liquidity_denominator_zero_not_adequate :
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

/-- 资本余额为零时返回 false（不达标），不误判为合规。 -/
theorem single_borrower_denominator_zero_not_adequate :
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

/-! ## 第 42 条第 2 款：抵质押物自取得之日起二年内处分（公历日期精确边界） -/

theorem disposal_years_value : moduleJudgments.disposalYears = 2 := rfl

/-- 对有效取得日，处分须为有效公历日期、不早于取得日，且不晚于取得日加二年周年日；
二年周年日由内核 `Ymd.addYearsClamped?` 精确计算（闰日取得时按对应年月末日封顶）。 -/
theorem disposal_within_iff (acquired disposal : Ymd) (hvalid : acquired.valid = true) :
    moduleJudgments.disposalWithin acquired disposal = true ↔
      disposal.valid = true ∧ acquired.le disposal = true ∧
        (match Ymd.addYearsClamped? acquired 2 with
         | some deadline => disposal.le deadline = true
         | none => False) := by
  rcases hdead : Ymd.addYearsClamped? acquired 2 with _ | deadline
  · simp [moduleJudgments, hdead]
  · simp [moduleJudgments, hdead, hvalid, Bool.and_eq_true, and_assoc]

/-- 精确边界见证：2020-01-01 取得，2022-01-01 为两年届满日当天（含本数）；
2022-01-02 与 2022-12-31（旧按整年年份误判为真的反例）均超期；早于取得日不满足。 -/
theorem disposal_boundary_witnesses :
    moduleJudgments.disposalWithin ⟨2020, 1, 1⟩ ⟨2022, 1, 1⟩ = true ∧
    moduleJudgments.disposalWithin ⟨2020, 1, 1⟩ ⟨2022, 1, 2⟩ = false ∧
    moduleJudgments.disposalWithin ⟨2020, 1, 1⟩ ⟨2021, 12, 31⟩ = true ∧
    moduleJudgments.disposalWithin ⟨2020, 1, 1⟩ ⟨2022, 12, 31⟩ = false ∧
    moduleJudgments.disposalWithin ⟨2020, 1, 1⟩ ⟨2019, 12, 31⟩ = false := by
  decide

/-- 闰日取得时周年日按 2 月末日封顶：2020-02-29 取得，2022-02-28 仍在期限内。 -/
theorem disposal_leap_day_boundary_witnesses :
    moduleJudgments.disposalWithin ⟨2020, 2, 29⟩ ⟨2022, 2, 28⟩ = true ∧
    moduleJudgments.disposalWithin ⟨2020, 2, 29⟩ ⟨2022, 3, 1⟩ = false := by
  decide

theorem disposal_invalid_acquired_rejected (acquired disposal : Ymd)
    (h : acquired.valid = false) :
    moduleJudgments.disposalWithin acquired disposal = false := by
  simp [moduleJudgments, Ymd.addYearsClamped?, h]

/-! ## 第 43 条：投资禁止范围与“国家另有规定除外”但书 -/

theorem prohibited_investment_four : moduleJudgments.prohibitedInvestmentCount = 4 := rfl

theorem article43_prohibitions :
    moduleJudgments.domesticTerritoryOnly = true ∧
    moduleJudgments.trustInvestmentProhibited = true ∧
    moduleJudgments.securitiesBusinessProhibited = true ∧
    moduleJudgments.nonSelfUseRealEstateInvestmentProhibited = true ∧
    moduleJudgments.nonBankFinancialEnterpriseInvestmentProhibited = true := by
  decide

theorem state_special_rule_allowed : moduleJudgments.stateSpecialRuleAllowed = true := rfl

theorem investment_permitted_iff (stateSpecialRule : Bool) :
    moduleJudgments.investmentPermitted stateSpecialRule = true ↔ stateSpecialRule = true := by
  cases stateSpecialRule <;> decide

theorem investment_prohibited_without_state_rule :
    moduleJudgments.investmentPermitted false = false := by
  decide

/-! ## 第 46 条：同业拆借资金用途限制 -/

theorem interbank_fixed_asset_loan_forbidden :
    moduleJudgments.interbankFixedAssetLoan = false := rfl

theorem interbank_investment_forbidden :
    moduleJudgments.interbankInvestment = false := rfl

theorem interbank_permitted_uses_three : moduleJudgments.interbankPermittedUseCount = 3 := rfl

end CnLaw.Semantics.CommercialBankLending
