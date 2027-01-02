import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LawSource

/-!
# 《中华人民共和国商业银行法》第三章：存款人保护与存款业务规则

本模块形式化第 29、30、31、32、33、56、58 条：储蓄存款四项原则、
个人储蓄与单位存款的查询／冻结／扣划例外结构、存款利率上下限、
给定比例下的存款准备金交存额、存款本息支付义务、年度报告三个月期限与公历会计年度。
存款利率上下限数值、准备金比例、是否具备法定例外均由主管机关规定或事实认定，
本模块只刻画规则结构与精确边界。

- 第 30 条对单位存款分别建模查询、冻结、扣划三类措施：查询的例外为“法律、行政法规”，
  冻结与扣划的例外仅为“法律”。`unit_query_exception_strictly_wider_than_freeze`
  证明两类冻结/扣划例外均包含于查询例外，并在同一事实（无法律、有行政法规）上严格分离。
- 第 32 条仅核验存款准备金交存额，按给定比例交叉相乘 `deposits * percent ≤ paid * 100`，
  不使用整数除法截断。留足备付金是另一项要求，本模块未建模，须另行核定。
- 第 56、58 条由本模块单独核验，其他模块不重复登记。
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
  /-- 第 30 条单位存款扣划：仅法律另有规定时允许。 -/
  unitDeductAllowed : Bool → Bool
  /-- 应缴准备金的精确分子（实际金额乘以 100 后的整数，未作除法截断）。 -/
  reserveRequiredScaled : Nat → Nat → Nat
  /-- 第 32 条存款准备金交存额的达标判据：`deposits * percent ≤ paid * 100`。 -/
  reserveOk : Nat → Nat → Nat → Bool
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
  unitDeductAllowed := fun law => law
  reserveRequiredScaled := fun deposits percent => deposits * percent
  reserveOk := fun deposits percent paid => decide (deposits * percent ≤ paid * 100)
  fullyPaid := fun owed paid => decide (owed ≤ paid)
  reportWithin := fun month => decide (month ≤ 3)

@[legal_model] def statuteModel : LegalModel DepositJudgments :=
  ⟨{ source := statuteText, methods := [.literal, .systematic]
     conclusion := "个人储蓄存款遵循存款自愿、取款自由、存款有息、为存款人保密；除法律另有规定外，商业银行有权拒绝任何单位或个人查询、冻结、扣划个人储蓄存款；对单位存款的查询以法律、行政法规为例外，冻结、扣划仅以法律为例外；应按人民银行规定交存准备金并按精确比例达标。"
     scopeNote := "仅建模第 29、30、31、32、33、56、58 条的存款保护、准备金与报告期间结构；利率、准备金比例与例外事实由外部核定。第 30 条分别定义单位查询、冻结、扣划三类允许谓词，扣划与冻结同样仅以法律为例外。第 32 条仅按给定比例以整数交叉相乘核验存款准备金交存额，不作除法截断；留足备付金的要求未建模，须另行核定。"
     externalFacts := ["是否存在法律或行政法规规定的例外、中国人民银行规定的利率上下限与准备金比例、存款金额与实缴准备金金额、存款本息数额、各年度实际闰年情况。"] },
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

theorem unit_freeze_iff (law : Bool) :
    moduleJudgments.unitFreezeAllowed law = true ↔ law = true := by
  cases law <;> decide

theorem unit_freeze_needs_law (law : Bool) :
    moduleJudgments.unitFreezeAllowed law = law := by
  cases law <;> rfl

theorem unit_no_law_no_freeze :
    moduleJudgments.unitFreezeAllowed false = false := by
  decide

theorem unit_deduct_iff (law : Bool) :
    moduleJudgments.unitDeductAllowed law = true ↔ law = true := by
  cases law <;> decide

theorem unit_deduct_needs_law (law : Bool) :
    moduleJudgments.unitDeductAllowed law = law := by
  cases law <;> rfl

theorem unit_no_law_no_deduct :
    moduleJudgments.unitDeductAllowed false = false := by
  decide

theorem unit_deduct_by_law :
    moduleJudgments.unitDeductAllowed true = true := by
  decide

/-- 单位查询的例外严格宽于冻结与扣划：凡冻结或扣划允许者查询必允许；
并在同一事实（无法律、有行政法规）上查询允许而冻结、扣划均不允许。 -/
theorem unit_query_exception_strictly_wider_than_freeze :
    (∀ law regulation, moduleJudgments.unitFreezeAllowed law = true →
      moduleJudgments.unitQueryAllowed law regulation = true) ∧
    (∀ law regulation, moduleJudgments.unitDeductAllowed law = true →
      moduleJudgments.unitQueryAllowed law regulation = true) ∧
    moduleJudgments.unitQueryAllowed false true = true ∧
    moduleJudgments.unitFreezeAllowed false = false ∧
    moduleJudgments.unitDeductAllowed false = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro law regulation h
    cases law <;> cases regulation <;> simp_all [moduleJudgments]
  · intro law regulation h
    cases law <;> cases regulation <;> simp_all [moduleJudgments]
  · decide
  · decide
  · decide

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

/-! ## 第 32 条：仅按给定比例精确核验存款准备金交存额；备付金是否留足另核 -/

theorem reserve_required_directive : moduleJudgments.reserveRequired = true := rfl

theorem reserve_required_scaled_formula (deposits percent : Nat) :
    moduleJudgments.reserveRequiredScaled deposits percent = deposits * percent := rfl

theorem reserve_ok_iff (deposits percent paid : Nat) :
    moduleJudgments.reserveOk deposits percent paid = true ↔
      deposits * percent ≤ paid * 100 := by
  simp [moduleJudgments]

theorem reserve_ok_monotone_paid (deposits percent paid paid' : Nat) (h : paid ≤ paid')
    (hok : moduleJudgments.reserveOk deposits percent paid = true) :
    moduleJudgments.reserveOk deposits percent paid' = true := by
  have h1 : deposits * percent ≤ paid * 100 := (reserve_ok_iff deposits percent paid).1 hok
  exact (reserve_ok_iff deposits percent paid').2
    (Nat.le_trans h1 (Nat.mul_le_mul_right 100 h))

theorem reserve_monotone_deposits (a b percent paid : Nat) (h : a ≤ b)
    (hok : moduleJudgments.reserveOk b percent paid = true) :
    moduleJudgments.reserveOk a percent paid = true := by
  have h1 : b * percent ≤ paid * 100 := (reserve_ok_iff b percent paid).1 hok
  exact (reserve_ok_iff a percent paid).2
    (Nat.le_trans (Nat.mul_le_mul_right percent h) h1)

theorem reserve_shortfall_rejected (deposits percent paid : Nat)
    (h : paid * 100 < deposits * percent) :
    moduleJudgments.reserveOk deposits percent paid = false := by
  have hn : ¬ deposits * percent ≤ paid * 100 := Nat.not_le.mpr h
  simp [moduleJudgments, hn]

/-- 精确边界：按 10% 比例，999 的应缴额为 99.9，实缴 99 不足额被拒绝，实缴 100 达标。 -/
theorem reserve_boundary_witnesses :
    moduleJudgments.reserveOk 1_000_000 10 100_000 = true ∧
    moduleJudgments.reserveOk 999 10 99 = false ∧
    moduleJudgments.reserveOk 999 10 100 = true ∧
    moduleJudgments.reserveOk 0 10 0 = true := by
  decide

/-- 评审反例：999 按 10% 的准备金不得因向下取整以实缴 99 放行。 -/
theorem reserve_999_10_99_rejected :
    moduleJudgments.reserveOk 999 10 99 = false := by
  decide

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
