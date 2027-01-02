import CnLaw.Findings.NationalAudit.Economic
import CnLaw.Semantics.Shared.StatutorySchedule

/-!
《个人所得税法》（2018 年修正，以下按 2019 年 1 月 1 日起的规则）
第 2、3、6、11 条与税率表一注 2，复核 532aaf0e8b05。

保留只看正文的初筛函数。对经核实适用非居民一般计税办法的境内应税所得，
一次只输入一个月的工资薪金或一项按次所得。收入来源、归属月份或次数、
特殊薪酬、协定待遇、其他减免及扣除另核。以下金额在最终征管舍入前比较。
-/
namespace CnLaw.Findings.NationalAudit.NonresidentIncomeTax

open CnLaw.Findings.NationalAudit.Economic
open CnLaw.Schedule CnLaw.Semantics.StatutorySchedule

/-- 月工资减五千元。其余三项每次减除 20% 费用，稿酬再乘 70%。
用 1/25 分表示税基，分别乘以 25、20、14 即可保留全部精度。 -/
def base25 (category : IncomeCategory9) (grossFen : Nat) : Option Nat :=
  match category with
  | .wages => some ((grossFen - 500000) * 25)
  | .laborService | .royalty => some (grossFen * 20)
  | .authorRemun => some (grossFen * 14)
  | .business | .interestDividend | .propertyLease | .propertyTransfer | .incidental => none

/-- 表一注 2 按月换算档距。1/25 分的税基再乘百分比，税额单位为 1/2500 分。 -/
def monthly : ProgressiveSchedule :=
  { comprehensiveTaxSchedule with
    steps := comprehensiveTaxSchedule.steps.map fun row =>
      { row with upper := row.upper / 12 * 2500 } }

def tax2500 (category : IncomeCategory9) (grossFen : Nat) : Option Nat :=
  (base25 category grossFen).map fun x => monthly.quickEval (x * 100)

/-- 只读第 2、3 条正文缺少的恰好是注 2 补入的四项，含零收入。 -/
theorem note_covers_iff (c : IncomeCategory9) (grossFen : Nat) :
    (tax2500 c grossFen).isSome = true ↔ pitArt3LiteralRate .nonResident c = none := by
  cases c <;> simp [tax2500, base25, pitArt3LiteralRate, isComprehensiveIncomeArt2]

/-- 核对其他五项仍各有正文税率，不进入注 2 月表。 -/
theorem other_rates (c : IncomeCategory9) (grossFen : Nat) :
    tax2500 c grossFen = none ↔
      (c = .business ∧ pitArt3LiteralRate .nonResident c = some .business5to35) ∨
      ((c = .interestDividend ∨ c = .propertyLease ∨ c = .propertyTransfer ∨ c = .incidental) ∧
        pitArt3LiteralRate .nonResident c = some .flat20) := by
  cases c <;> simp [tax2500, base25, pitArt3LiteralRate, isComprehensiveIncomeArt2]

/-- 对全部收入逐项核对。工资薪金的费用扣除不传给按次三项。 -/
theorem four_bases (g : Nat) :
    tax2500 .wages g = some (monthly.quickEval ((g - 500000) * 2500)) ∧
    tax2500 .laborService g = some (monthly.quickEval (g * 2000)) ∧
    tax2500 .authorRemun g = some (monthly.quickEval (g * 1400)) ∧
    tax2500 .royalty g = some (monthly.quickEval (g * 2000)) := by
  simp [tax2500, base25, Nat.mul_assoc]

/-- 年表六个上限都可以整除 12。逐档核对月上限、税率和内核推导的速算扣除数。 -/
theorem converted_rows :
    (∀ row ∈ comprehensiveTaxSchedule.steps, row.upper % 12 = 0) ∧
    monthly.deriveQuickRows =
      [⟨some (300000 * 2500), 3, 0⟩,
       ⟨some (1200000 * 2500), 10, 21000 * 2500⟩,
       ⟨some (2500000 * 2500), 20, 141000 * 2500⟩,
       ⟨some (3500000 * 2500), 25, 266000 * 2500⟩,
       ⟨some (5500000 * 2500), 30, 441000 * 2500⟩,
       ⟨some (8000000 * 2500), 35, 716000 * 2500⟩,
       ⟨none, 45, 1516000 * 2500⟩] := by
  decide +kernel

theorem monthly_valid :
    monthly.valid = true ∧ monthly.ratesBounded = true ∧ monthly.exactBoundaries = true := by
  decide +kernel

/-- 刻度内的速算结果等于分段累加结果。 -/
theorem monthly_marginal (x : Nat) : monthly.quickEval x = monthly.marginalSum x :=
  monthly.quickEval_eq_marginalSum monthly_valid.1 monthly_valid.2.2 x

/-- 不提前舍入。税基以 1/25 分输入，七档分别直接乘百分数并减相应扣除数。 -/
theorem exact_monthly_tax (x : Nat) :
    monthly.quickEval (x * 100) =
      if x ≤ 300000 * 25 then x * 3
      else if x ≤ 1200000 * 25 then x * 10 - 21000 * 2500
      else if x ≤ 2500000 * 25 then x * 20 - 141000 * 2500
      else if x ≤ 3500000 * 25 then x * 25 - 266000 * 2500
      else if x ≤ 5500000 * 25 then x * 30 - 441000 * 2500
      else if x ≤ 8000000 * 25 then x * 35 - 716000 * 2500
      else x * 45 - 1516000 * 2500 := by
  have scale (rate : Nat) : x * 100 * rate / 100 = x * rate := by
    rw [Nat.mul_right_comm, Nat.mul_div_cancel _ (by decide)]
  have cutoff (n : Nat) : x * 100 ≤ n * 25 * 100 ↔ x ≤ n * 25 := by omega
  change (if x * 100 ≤ 300000 * 25 * 100 then x * 100 * 3 / 100 - 0
      else if x * 100 ≤ 1200000 * 25 * 100 then x * 100 * 10 / 100 - 21000 * 2500
      else if x * 100 ≤ 2500000 * 25 * 100 then x * 100 * 20 / 100 - 141000 * 2500
      else if x * 100 ≤ 3500000 * 25 * 100 then x * 100 * 25 / 100 - 266000 * 2500
      else if x * 100 ≤ 5500000 * 25 * 100 then x * 100 * 30 / 100 - 441000 * 2500
      else if x * 100 ≤ 8000000 * 25 * 100 then x * 100 * 35 / 100 - 716000 * 2500
      else x * 100 * 45 / 100 - 1516000 * 2500) = _
  simp only [cutoff, scale, Nat.sub_zero]

/-- 提高税基时税额和扣税后的税基均不下降，含所有跨档输入。 -/
theorem tax_and_net_monotone (x y : Nat) (h : x ≤ y) :
    monthly.quickEval x ≤ monthly.quickEval y ∧
    x - monthly.quickEval x ≤ y - monthly.quickEval y := by
  refine ⟨?_, monthly.netAfterQuick_monotone monthly_valid.1 monthly_valid.2.1
    monthly_valid.2.2 h⟩
  rw [monthly_marginal, monthly_marginal]
  exact monthly.marginalSum_monotone h

/-- 六个应纳税所得额临界点（分）。从前一分到临界点仍用原边际税率，
从临界点到后一分改用新税率。税额增量用 1/2500 分表示。 -/
theorem six_edges :
    [ (300000, 3, 10), (1200000, 10, 20), (2500000, 20, 25),
      (3500000, 25, 30), (5500000, 30, 35), (8000000, 35, 45) ].all
      (fun (edgeFen, lo, hi) =>
        let tax := fun n => monthly.quickEval (n * 2500)
        tax (edgeFen - 1) + lo * 25 == tax edgeFen &&
        tax edgeFen + hi * 25 == tax (edgeFen + 1)) = true := by
  decide +kernel

/-- 复核算例。分别取得 3 万元，月工资、一次劳务、一次稿酬、一次特许权使用费分开核。 -/
theorem same_gross :
    tax2500 .wages 3000000 = some (359000 * 2500) ∧
    tax2500 .laborService 3000000 = some (339000 * 2500) ∧
    tax2500 .authorRemun 3000000 = some (195000 * 2500) ∧
    tax2500 .royalty 3000000 = some (339000 * 2500) := by decide +kernel

/-- 工资减除额前后各一分，另看按次所得 1 分时中间值的精度。 -/
theorem sub_fen :
    tax2500 .wages 499999 = some 0 ∧ tax2500 .wages 500000 = some 0 ∧
    tax2500 .wages 500001 = some 75 ∧ tax2500 .laborService 1 = some 60 ∧
    tax2500 .authorRemun 1 = some 42 ∧ tax2500 .royalty 1 = some 60 := by decide +kernel

end CnLaw.Findings.NationalAudit.NonresidentIncomeTax
