import CnLaw.Semantics.Social.MaternityInsurance.Benefits
import CnLaw.Semantics.Social.MaternityInsurance.GuangdongBenefits

/-!
《社会保险法》第 54、56 条复核线索 ae8231661021。复用广东经办规程第 9、21、33 条
的已有模型，检验职工生育时的单位工资取数。是否本年度新参保须独立查明。
金额单位为分，分以下保留有理数。没有算出金额不代表核定为零或否定待遇资格。
-/
namespace CnLaw.Examples.GuangdongMaternityBase

open CnLaw.Semantics.GuangdongMaternity

/-- 对任意本年度新参保单位，直接用缴费起止月和本年工资记录刻画每一笔输出。 -/
theorem new_amount_iff (r : Records) (m : Month) (c : Contributions)
    (id days : Nat) (amountFen : Rat) :
    allowance r m c (.employee id true) days = some amountFen ↔
      (20240701 ≤ m.first ∧ m.first < 20270701) ∧
      (c.start.serial + 1 ≤ m.serial ∧
        ∀ s, c.stop = some s → m.serial < s.serial + 1) ∧
      0 < days ∧ ∃ wageFen, r.newEmployerFen id m.year = some wageFen ∧
        0 < wageFen ∧ (wageFen : Rat) / 30 * days = amountFen := by
  rw [allowance_some_iff, active_iff]
  have unit (w : Rat) : w / 1 = w := by
    simpa using (Rat.div_mul_cancel (a := w) (b := 1) (by decide))
  cases h : r.newEmployerFen id m.year with
  | none => simp [base, h]
  | some w =>
    cases w with
    | zero => simp [base, h, average]
    | succ w => simp [base, h, average, unit]

/-- 明列全部不出金额的情形，包括仅有零工资记录和核定天数为零。 -/
theorem new_amount_none_iff (r : Records) (m : Month) (c : Contributions)
    (id days : Nat) :
    allowance r m c (.employee id true) days = none ↔
      m.first < 20240701 ∨ 20270701 ≤ m.first ∨
      m.serial ≤ c.start.serial ∨ (∃ s, c.stop = some s ∧ s.serial < m.serial) ∨
      days = 0 ∨ r.newEmployerFen id m.year = none ∨
      r.newEmployerFen id m.year = some 0 := by
  rw [allowance_none_iff]
  cases hc : c.stop <;> cases hw : r.newEmployerFen id m.year <;>
    simp [base, hw, average_none_iff, active, hc] <;> grind

/-- 工资来源隔离。改变其他年度、其他单位及所有上年缴费记录，不影响当年新参保分支。 -/
theorem new_amount_independent (r s : Records) (m : Month) (c : Contributions)
    (id days : Nat) (h : r.newEmployerFen id m.year = s.newEmployerFen id m.year) :
    allowance r m c (.employee id true) days =
      allowance s m c (.employee id true) days := by
  simp [allowance, base, h]

/-- 既有单位的上年工资记录缺失、总额为零或累计参保人次为零时，不能改用本年工资。 -/
theorem prior_unusable (r : Records) (m : Month) (c : Contributions) (id days : Nat)
    (h : r.payroll id (m.year - 1) = none ∨
      ∃ totalFen count, r.payroll id (m.year - 1) = some (totalFen, count) ∧
        (totalFen = 0 ∨ count = 0)) :
    allowance r m c (.employee id false) days = none := by
  rw [allowance_none_iff]
  right; right; right; right
  rcases h with h | ⟨totalFen, count, h, hz⟩
  · simp [base, h]
  · rw [employee_base r m.year id totalFen count h, average_none_iff]
    exact hz

/-- 缺少上年记录时，能得到金额的单位类型、缴费段和工资条件。 -/
theorem no_prior_amount_iff (r : Records) (m : Month) (c : Contributions)
    (id days : Nat) (newThisYear : Bool) (amountFen : Rat)
    (h : r.payroll id (m.year - 1) = none) :
    allowance r m c (.employee id newThisYear) days = some amountFen ↔
      newThisYear = true ∧ (20240701 ≤ m.first ∧ m.first < 20270701) ∧
      (c.start.serial + 1 ≤ m.serial ∧
        ∀ s, c.stop = some s → m.serial < s.serial + 1) ∧
      0 < days ∧ ∃ wageFen, r.newEmployerFen id m.year = some wageFen ∧
        0 < wageFen ∧ (wageFen : Rat) / 30 * days = amountFen := by
  cases newThisYear
  · simp [prior_unusable r m c id days (.inl h)]
  · simp only [new_amount_iff, true_and]

private def records (currentFen : Option Nat) : Records where
  urbanFullScopeFen _ _ := none
  payroll _ _ := none
  newEmployerFen
    | 1, 2025 => currentFen
    | _, _ => none

/-- 2025 年 3 月首次足额缴费，5 月单胎顺产，核定 98 天。全国待遇入口与广东金额分开核对。 -/
theorem may_2025 :
    let pay := allowance (records (some 900000)) ⟨2025, 4⟩ ⟨⟨2025, 2⟩, none⟩
    CnLaw.Semantics.MaternityBenefits.allowance
      ⟨some true, some .employee⟩ (some .maternityLeave) = some true ∧
    pay (.employee 1 true) 98 = some 2940000 ∧
    pay (.employee 1 false) 98 = none := by decide +kernel

/-- 只变更工资一分时保留分以下差额。缺失和零值均不产生金额。 -/
theorem wage_boundaries :
    let pay := fun w => allowance (records w) ⟨2025, 4⟩ ⟨⟨2025, 2⟩, none⟩ (.employee 1 true) 98
    pay none = none ∧ pay (some 0) = none ∧
    pay (some 899999) = some (2940000 - 49 / 15) ∧
    pay (some 900001) = some (2940000 + 49 / 15) := by decide +kernel

/-- 3 月首缴、5 月停缴。仅检查事件月是否落在缴费窗口内。 -/
theorem contribution_months :
    let c : Contributions := ⟨⟨2025, 2⟩, some ⟨2025, 4⟩⟩
    active c ⟨2025, 2⟩ = false ∧ active c ⟨2025, 3⟩ = true ∧
    active c ⟨2025, 4⟩ = true ∧ active c ⟨2025, 5⟩ = false := by decide +kernel

/-- 同一单位 2025 年首次参保，次年按上一自然年的缴费工资总额和累计参保人次取数。
故意保留另一年度的记录，检验是否误用本年分支或错误年份。 -/
theorem year_change :
    let r : Records := {
      records (some 900000) with
      payroll := fun id y => if id = 1 ∧ y = 2025 then some (2400001, 3) else none }
    let c : Contributions := ⟨⟨2025, 9⟩, none⟩
    allowance r ⟨2025, 11⟩ c (.employee 1 true) 98 = some 2940000 ∧
    allowance r ⟨2026, 0⟩ c (.employee 1 false) 98 = some (2400001 / 3 / 30 * 98) := by
  decide +kernel

end CnLaw.Examples.GuangdongMaternityBase
