import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LawSource

/-!
# 《中华人民共和国商业银行法》第三章：存款人保护与存款业务规则

本模块形式化第 29、30、31、32、33、56、58 条：储蓄存款四项原则、
个人储蓄与单位存款的查询／冻结／扣划例外结构、存款利率上下限、
存款准备金与备付金、存款本息支付义务、年度报告三个月期限与公历会计年度。
存款利率上下限数值、准备金比例、是否具备法定例外均由主管机关规定或事实认定，
本模块只刻画规则结构与精确边界。
-/

namespace CnLaw.Semantics.CommercialBankDeposits

open CnLaw CnLaw.LawSource CnLaw.LegalModel

@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_03_008", "2015-10-01", ArticleId.ordinary 29, "0"⟩
  quotation := "商业银行办理个人储蓄存款业务，应当遵循存款自愿、取款自由、存款有息、为存款人保密的原则。对个人储蓄存款，商业银行有权拒绝任何单位或者个人查询、冻结、扣划，但法律另有规定的除外。"

@[legal_model] structure DepositJudgments where
  voluntary : Bool
  withdrawalFree : Bool
  interestBearing : Bool
  confidentiality : Bool
  personalQueryNeedsLaw : Bool
  personalFreezeNeedsLaw : Bool
  personalDeductNeedsLaw : Bool
  unitQueryNeedsLawOrRegulation : Bool
  unitFreezeNeedsLaw : Bool
  unitDeductNeedsLaw : Bool
  rateBounded : Bool
  reserveRequired : Bool
  paymentDue : Bool
  reportDueMonths : Nat
  accountingYearStartMonth : Nat
  accountingYearEndMonth : Nat
  accountingYearDays : Bool → Nat
  rateInBounds : Nat → Nat → Nat → Bool
  rateIntervalValid : Nat → Nat → Bool
  personalQueryAllowed : Bool → Bool
  personalFreezeAllowed : Bool → Bool
  personalDeductAllowed : Bool → Bool
  unitQueryAllowed : Bool → Bool → Bool
  unitFreezeAllowed : Bool → Bool
  reserveFor : Nat → Nat → Nat
  reserveOk : Nat → Nat → Bool
  fullyPaid : Nat → Nat → Bool
  reportWithin : Nat → Bool

@[legal_model] def moduleJudgments : DepositJudgments where
  voluntary := true
  withdrawalFree := true
  interestBearing := true
  confidentiality := true
  personalQueryNeedsLaw := true
  personalFreezeNeedsLaw := true
  personalDeductNeedsLaw := true
  unitQueryNeedsLawOrRegulation := true
  unitFreezeNeedsLaw := true
  unitDeductNeedsLaw := true
  rateBounded := true
  reserveRequired := true
  paymentDue := true
  reportDueMonths := 3
  accountingYearStartMonth := 1
  accountingYearEndMonth := 12
  accountingYearDays := fun leap => if leap then 366 else 365
  rateInBounds := fun lower upper r => decide (lower ≤ r ∧ r ≤ upper)
  rateIntervalValid := fun lower upper => decide (lower ≤ upper)
  personalQueryAllowed := fun legal => legal
  personalFreezeAllowed := fun legal => legal
  personalDeductAllowed := fun legal => legal
  unitQueryAllowed := fun law regulation => law || regulation
  unitFreezeAllowed := fun law => law
  reserveFor := fun deposits percent => deposits * percent / 100
  reserveOk := fun required paid => decide (required ≤ paid)
  fullyPaid := fun owed paid => decide (owed ≤ paid)
  reportWithin := fun month => decide (month ≤ 3)

@[legal_model] def statuteModel : LegalModel DepositJudgments :=
  ⟨{ source := statuteText, methods := [.literal, .systematic]
     conclusion := "个人储蓄存款遵循存款自愿、取款自由、存款有息、为存款人保密；除法律另有规定外，商业银行有权拒绝任何单位或个人查询、冻结、扣划个人储蓄存款。"
     scopeNote := "仅建模第 29、30、31、32、33、56、58 条的存款保护与报告期间结构；利率、准备金比例与例外事实由外部核定。"
     externalFacts := ["是否存在法律或行政法规规定的例外、中国人民银行规定的利率上下限与准备金比例、存款本息数额、各年度实际闰年情况。"] },
   moduleJudgments⟩

/-! ## 第 29 条：个人储蓄四项原则 -/

theorem voluntary_principle : moduleJudgments.voluntary = true := rfl
theorem withdrawal_free_principle : moduleJudgments.withdrawalFree = true := rfl
theorem interest_bearing_principle : moduleJudgments.interestBearing = true := rfl
theorem confidentiality_principle : moduleJudgments.confidentiality = true := rfl

theorem four_deposit_principles :
    moduleJudgments.voluntary = true ∧ moduleJudgments.withdrawalFree = true ∧
    moduleJudgments.interestBearing = true ∧ moduleJudgments.confidentiality = true := by
  decide

/-! ## 第 29 条第 2 款、第 30 条：查询冻结扣划的例外结构 -/

theorem personal_query_iff (legal : Bool) :
    moduleJudgments.personalQueryAllowed legal = true ↔ legal = true := by
  simp [moduleJudgments]

theorem personal_freeze_iff (legal : Bool) :
    moduleJudgments.personalFreezeAllowed legal = true ↔ legal = true := by
  simp [moduleJudgments]

theorem personal_deduct_iff (legal : Bool) :
    moduleJudgments.personalDeductAllowed legal = true ↔ legal = true := by
  simp [moduleJudgments]

theorem personal_no_law_no_query :
    moduleJudgments.personalQueryAllowed false = false := by
  decide

theorem personal_no_law_no_freeze :
    moduleJudgments.personalFreezeAllowed false = false := by
  decide

theorem personal_no_law_no_deduct :
    moduleJudgments.personalDeductAllowed false = false := by
  decide

theorem unit_query_iff (law regulation : Bool) :
    moduleJudgments.unitQueryAllowed law regulation = true ↔ (law = true ∨ regulation = true) := by
  simp [moduleJudgments]

theorem unit_query_by_law (regulation : Bool) :
    moduleJudgments.unitQueryAllowed true regulation = true := by
  cases regulation <;> decide

theorem unit_query_by_regulation (law : Bool) :
    moduleJudgments.unitQueryAllowed law true = true := by
  cases law <;> decide

theorem unit_query_neither :
    moduleJudgments.unitQueryAllowed false false = false := by
  decide

theorem unit_freeze_needs_law (law : Bool) :
    moduleJudgments.unitFreezeAllowed law = law := by
  cases law <;> rfl

theorem unit_no_law_no_freeze :
    moduleJudgments.unitFreezeAllowed false = false := by
  decide

theorem unit_query_exception_strictly_wider_than_freeze :
    moduleJudgments.unitQueryAllowed false true = true ∧
    moduleJudgments.unitFreezeAllowed true = true := by
  decide

/-! ## 第 31 条：存款利率须落在人民银行规定上下限内 -/

theorem rate_in_bounds_iff (lower upper r : Nat) :
    moduleJudgments.rateInBounds lower upper r = true ↔ (lower ≤ r ∧ r ≤ upper) := by
  simp [moduleJudgments]

theorem rate_interval_valid_iff (lower upper : Nat) :
    moduleJudgments.rateIntervalValid lower upper = true ↔ lower ≤ upper := by
  simp [moduleJudgments]

theorem rate_lower_endpoint (lower upper : Nat) (h : lower ≤ upper) :
    moduleJudgments.rateInBounds lower upper lower = true := by
  exact (rate_in_bounds_iff lower upper lower).2 ⟨Nat.le_refl _, h⟩

theorem rate_upper_endpoint (lower upper : Nat) (h : lower ≤ upper) :
    moduleJudgments.rateInBounds lower upper upper = true := by
  exact (rate_in_bounds_iff lower upper upper).2 ⟨h, Nat.le_refl _⟩

theorem rate_below_rejected (lower upper r : Nat) (h : r < lower) :
    moduleJudgments.rateInBounds lower upper r = false := by
  have hnr : ¬ lower ≤ r := Nat.not_le.mpr h
  simp [moduleJudgments, hnr]

theorem rate_above_rejected (lower upper r : Nat) (h : upper < r) :
    moduleJudgments.rateInBounds lower upper r = false := by
  have hnr : ¬ r ≤ upper := Nat.not_le.mpr h
  simp [moduleJudgments, hnr]

theorem rate_bounded_directive : moduleJudgments.rateBounded = true := rfl

theorem rate_witnesses :
    moduleJudgments.rateIntervalValid 10 20 = true ∧
    moduleJudgments.rateInBounds 10 20 10 = true ∧
    moduleJudgments.rateInBounds 10 20 20 = true ∧
    moduleJudgments.rateInBounds 10 20 9 = false ∧
    moduleJudgments.rateInBounds 10 20 21 = false := by
  decide

/-! ## 第 32 条：存款准备金与备付金 -/

theorem reserve_required_directive : moduleJudgments.reserveRequired = true := rfl

theorem reserve_formula (deposits percent : Nat) :
    moduleJudgments.reserveFor deposits percent = deposits * percent / 100 := rfl

theorem reserve_witnesses :
    moduleJudgments.reserveFor 1_000_000 10 = 100_000 ∧
    moduleJudgments.reserveFor 999 10 = 99 ∧
    moduleJudgments.reserveFor 0 10 = 0 := by
  decide

theorem reserve_monotone_deposits (a b percent : Nat) (h : a ≤ b) :
    moduleJudgments.reserveFor a percent ≤ moduleJudgments.reserveFor b percent := by
  simp only [moduleJudgments, DepositJudgments.reserveFor]
  exact Nat.div_le_div_right (Nat.mul_le_mul_right percent h)

theorem reserve_ok_iff (required paid : Nat) :
    moduleJudgments.reserveOk required paid = true ↔ required ≤ paid := by
  simp [moduleJudgments]

theorem reserve_ok_monotone (required paid paid' : Nat) (h : paid ≤ paid')
    (hok : moduleJudgments.reserveOk required paid = true) :
    moduleJudgments.reserveOk required paid' = true := by
  have h1 : required ≤ paid := (reserve_ok_iff required paid).1 hok
  exact (reserve_ok_iff required paid').2 (Nat.le_trans h1 h)

theorem reserve_shortfall_rejected (required paid : Nat) (h : paid < required) :
    moduleJudgments.reserveOk required paid = false := by
  have hn : ¬ required ≤ paid := Nat.not_le.mpr h
  simpa [moduleJudgments, hn]

/-! ## 第 33 条：存款本息支付义务 -/

theorem payment_due_directive : moduleJudgments.paymentDue = true := rfl

theorem fully_paid_iff (owed paid : Nat) :
    moduleJudgments.fullyPaid owed paid = true ↔ owed ≤ paid := by
  simp [moduleJudgments]

theorem full_payment_sufficient (owed : Nat) :
    moduleJudgments.fullyPaid owed owed = true := by
  rw [fully_paid_iff]
  exact Nat.le_refl _

theorem overpayment_sufficient (owed paid : Nat) (h : owed ≤ paid) :
    moduleJudgments.fullyPaid owed paid = true := by
  exact (fully_paid_iff owed paid).2 h

theorem underpayment_insufficient (owed paid : Nat) (h : paid < owed) :
    moduleJudgments.fullyPaid owed paid = false := by
  have hn : ¬ owed ≤ paid := Nat.not_le.mpr h
  simpa [moduleJudgments, hn]

theorem payment_monotone (owed a b : Nat) (h : a ≤ b)
    (ha : moduleJudgments.fullyPaid owed a = true) :
    moduleJudgments.fullyPaid owed b = true := by
  have h1 : owed ≤ a := (fully_paid_iff owed a).1 ha
  exact (fully_paid_iff owed b).2 (Nat.le_trans h1 h)

/-! ## 第 56 条：每一会计年度终了三个月内公布 -/

theorem report_due_months : moduleJudgments.reportDueMonths = 3 := rfl

theorem report_within_iff (month : Nat) :
    moduleJudgments.reportWithin month = true ↔ month ≤ 3 := by
  simp [moduleJudgments]

theorem report_deadline_boundary :
    moduleJudgments.reportWithin 3 = true ∧ moduleJudgments.reportWithin 4 = false := by
  decide

theorem report_within_monotone (a b : Nat) (h : a ≤ b)
    (hb : moduleJudgments.reportWithin b = true) :
    moduleJudgments.reportWithin a = true := by
  have h1 : b ≤ 3 := (report_within_iff b).1 hb
  exact (report_within_iff a).2 (Nat.le_trans h h1)

/-! ## 第 58 条：会计年度自公历 1 月 1 日至 12 月 31 日 -/

theorem accounting_year_start : moduleJudgments.accountingYearStartMonth = 1 := rfl
theorem accounting_year_end : moduleJudgments.accountingYearEndMonth = 12 := rfl

theorem common_year_days : moduleJudgments.accountingYearDays false = 365 := rfl
theorem leap_year_days : moduleJudgments.accountingYearDays true = 366 := rfl

theorem accounting_year_positive (leap : Bool) : 0 < moduleJudgments.accountingYearDays leap := by
  cases leap <;> decide

theorem accounting_year_month_span :
    moduleJudgments.accountingYearStartMonth = 1 ∧
    moduleJudgments.accountingYearEndMonth = 12 := by
  decide

end CnLaw.Semantics.CommercialBankDeposits
