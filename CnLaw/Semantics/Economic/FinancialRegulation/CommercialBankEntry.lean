import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LawSource

/-!
# 《中华人民共和国商业银行法》第二章：设立、注册资本与准入阈值

本模块形式化第 2、11、12、13、19、23、24、28 条的准入结构：
业务范围界定、审批前置、注册资本三档最低限额、分支机构营运资金总额
不超过总行资本金总额的百分之六十、第 23 条第二款两类六个月吊销触发、
以及购买股份总额百分之五以上须事先批准。条文原文见 `statuteText`，
第 23 条第二款另有独立法源 `article23Source` 与模型 `article23Model`。
解释取向见 `statuteModel`。事实认定（何为“正当事由”、如何计算资本金总额、未开业与停业起止如何计入完整月数）
由主管机关认定，不在本模块数值结论范围内。
-/

namespace CnLaw.Semantics.CommercialBankEntry

open CnLaw CnLaw.LawSource CnLaw.LegalModel

@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_03_008", "2015-10-01", ArticleId.ordinary 13, "0"⟩
  quotation := "设立全国性商业银行的注册资本最低限额为十亿元人民币。设立城市商业银行的注册资本最低限额为一亿元人民币，设立农村商业银行的注册资本最低限额为五千万元人民币。注册资本应当是实缴资本。国务院银行业监督管理机构根据审慎监管的要求可以调整注册资本最低限额，但不得少于前款规定的限额。"

@[legal_model] structure EntryJudgments where
  nationalFloor : Nat
  cityFloor : Nat
  ruralFloor : Nat
  paidInRequired : Bool
  adjustNotBelowFloor : Bool
  conditionCount : Nat
  businessItemCount : Nat
  branchApprovalRequired : Bool
  branchFundsCapPercent : Nat
  shareholdingPercent : Nat
  shareChangePercent : Nat
  eligible : Nat → Nat → Bool
  branchFundsOk : Nat → Nat → Bool
  shareholdingTrigger : Nat → Nat → Bool
  changeTrigger : Nat → Nat → Bool

@[legal_model] def moduleJudgments : EntryJudgments where
  nationalFloor := 1_000_000_000
  cityFloor := 100_000_000
  ruralFloor := 50_000_000
  paidInRequired := true
  adjustNotBelowFloor := true
  conditionCount := 5
  businessItemCount := 14
  branchApprovalRequired := true
  branchFundsCapPercent := 60
  shareholdingPercent := 5
  shareChangePercent := 5
  eligible := fun floor capital => decide (floor ≤ capital)
  branchFundsOk := fun total funds => decide (funds * 100 ≤ total * 60)
  shareholdingTrigger := fun shares total => decide (5 * total ≤ 100 * shares)
  changeTrigger := fun shares total => decide (5 * total ≤ 100 * shares)

@[legal_model] def statuteModel : LegalModel EntryJudgments :=
  ⟨{ source := statuteText, methods := [.literal, .systematic]
     conclusion := "商业银行注册资本三档最低限额为全国性十亿元、城市一亿元、农村五千万元；分支机构营运资金总额不得超过总行资本金总额的百分之六十；购买股份总额百分之五以上须事先经批准。"
     scopeNote := "仅建模第 2、11、12、13、19、24、28 条的准入与阈值结构，不判定具体申请人资格事实；第 23 条第二款两类吊销触发由同一模块的独立法源模型 article23Model 刻画。"
     externalFacts := ["申请人实际上级类型（全国性/城市/农村）、实缴资本数额、总行资本金总额与各分支机构营运资金额、股份购买的实际比例。"] },
   moduleJudgments⟩

/-! ## 注册资本三档最低限额 -/

theorem national_floor_value : moduleJudgments.nationalFloor = 1_000_000_000 := rfl
theorem city_floor_value : moduleJudgments.cityFloor = 100_000_000 := rfl
theorem rural_floor_value : moduleJudgments.ruralFloor = 50_000_000 := rfl

theorem rural_lt_city : moduleJudgments.ruralFloor < moduleJudgments.cityFloor := by decide
theorem city_lt_national : moduleJudgments.cityFloor < moduleJudgments.nationalFloor := by decide
theorem rural_lt_national : moduleJudgments.ruralFloor < moduleJudgments.nationalFloor := by decide
theorem all_floors_positive : 0 < moduleJudgments.ruralFloor ∧ 0 < moduleJudgments.cityFloor ∧ 0 < moduleJudgments.nationalFloor := by decide
theorem paid_in_required : moduleJudgments.paidInRequired = true := rfl
theorem adjustment_floor_guard : moduleJudgments.adjustNotBelowFloor = true := rfl

theorem eligible_iff (floor capital : Nat) :
    moduleJudgments.eligible floor capital = true ↔ floor ≤ capital := by
  simp [moduleJudgments]

theorem eligible_monotone (floor a b : Nat) (h : a ≤ b)
    (ha : moduleJudgments.eligible floor a = true) :
    moduleJudgments.eligible floor b = true := by
  have h1 : floor ≤ a := (eligible_iff floor a).1 ha
  exact (eligible_iff floor b).2 (Nat.le_trans h1 h)

theorem eligible_antisymm (floor capital : Nat)
    (h : moduleJudgments.eligible floor capital = true) :
    moduleJudgments.eligible capital floor = true ↔ capital = floor := by
  rw [eligible_iff]
  constructor
  · intro h2; exact Nat.le_antisymm h2 ((eligible_iff floor capital).1 h)
  · intro h2; subst h2; exact Nat.le_refl _

theorem below_floor_rejected (floor capital : Nat) (h : capital < floor) :
    moduleJudgments.eligible floor capital = false := by
  have hn : ¬ floor ≤ capital := Nat.not_le.mpr h
  simpa [moduleJudgments, hn]

theorem national_boundary_witnesses :
    moduleJudgments.eligible moduleJudgments.nationalFloor 1_000_000_000 = true ∧
    moduleJudgments.eligible moduleJudgments.nationalFloor 999_999_999 = false := by
  decide

theorem city_boundary_witnesses :
    moduleJudgments.eligible moduleJudgments.cityFloor 100_000_000 = true ∧
    moduleJudgments.eligible moduleJudgments.cityFloor 99_999_999 = false := by
  decide

theorem rural_boundary_witnesses :
    moduleJudgments.eligible moduleJudgments.ruralFloor 50_000_000 = true ∧
    moduleJudgments.eligible moduleJudgments.ruralFloor 49_999_999 = false := by
  decide

theorem national_eligible_implies_city_floor (capital : Nat)
    (h : moduleJudgments.eligible moduleJudgments.nationalFloor capital = true) :
    moduleJudgments.eligible moduleJudgments.cityFloor capital = true := by
  have h1 : moduleJudgments.nationalFloor ≤ capital := (eligible_iff _ _).1 h
  exact (eligible_iff _ _).2 (Nat.le_trans (Nat.le_of_lt (by decide : moduleJudgments.cityFloor < moduleJudgments.nationalFloor)) h1)

/-! ## 设立条件与业务范围计数 -/

theorem five_establishment_conditions : moduleJudgments.conditionCount = 5 := rfl
theorem fourteen_business_items : moduleJudgments.businessItemCount = 14 := rfl
theorem business_items_positive : 0 < moduleJudgments.businessItemCount := by decide

/-! ## 分支机构与营运资金总额上限 -/

theorem branch_approval_required : moduleJudgments.branchApprovalRequired = true := rfl
theorem branch_cap_percent : moduleJudgments.branchFundsCapPercent = 60 := rfl

theorem branch_funds_ok_iff (total funds : Nat) :
    moduleJudgments.branchFundsOk total funds = true ↔ funds * 100 ≤ total * 60 := by
  simp [moduleJudgments]

theorem branch_funds_monotone_total (total funds total' : Nat) (h : total ≤ total')
    (hok : moduleJudgments.branchFundsOk total funds = true) :
    moduleJudgments.branchFundsOk total' funds = true := by
  have h1 : funds * 100 ≤ total * 60 := (branch_funds_ok_iff _ _).1 hok
  exact (branch_funds_ok_iff _ _).2 (by omega)

theorem branch_funds_monotone_funds (total a b : Nat) (h : a ≤ b)
    (hb : moduleJudgments.branchFundsOk total b = true) :
    moduleJudgments.branchFundsOk total a = true := by
  have h1 : b * 100 ≤ total * 60 := (branch_funds_ok_iff _ _).1 hb
  exact (branch_funds_ok_iff _ _).2 (by omega)

theorem branch_funds_at_cap_ok (total : Nat) :
    moduleJudgments.branchFundsOk total (total * 60 / 100) = true := by
  rw [branch_funds_ok_iff]
  exact Nat.div_mul_le_self (total * 60) 100

theorem branch_funds_over_cap_rejected (total funds : Nat)
    (h : total * 60 < funds * 100) :
    moduleJudgments.branchFundsOk total funds = false := by
  have hn : ¬ funds * 100 ≤ total * 60 := Nat.not_le.mpr h
  simpa [moduleJudgments, hn]

theorem branch_funds_zero_total (funds : Nat)
    (h : moduleJudgments.branchFundsOk 0 funds = true) : funds = 0 := by
  have h1 : funds * 100 ≤ 0 * 60 := (branch_funds_ok_iff 0 funds).1 h
  omega

theorem branch_funds_cap_witness :
    moduleJudgments.branchFundsOk 1_000_000_000 600_000_000 = true ∧
    moduleJudgments.branchFundsOk 1_000_000_000 600_000_001 = false := by
  decide

/-! ## 第 23 条第二款：未开业与自行停业的六个月吊销触发 -/

@[legal_source] def article23Source : SourceText where
  provision := ⟨.registered "cn_03_008", "2015-10-01", ArticleId.ordinary 23, "2"⟩
  quotation := "商业银行及其分支机构自取得营业执照之日起无正当理由超过六个月未开业的，或者开业后自行停业连续六个月以上的，由国务院银行业监督管理机构吊销其经营许可证，并予以公告。"

/-- 第 23 条第二款的两类期限判定分别登记，避免把前一分支的“超过六个月”
与后一分支的“六个月以上”混为同一阈值。`months` 均为已届满的完整月数，
不把六个月折算为固定天数。未开业是否具有正当理由、停业是否自行且连续，
以及吊销、公告程序均由外部事实或主管机关认定。 -/
@[legal_model] structure Article23Judgments where
  nonCommencementMonths : Nat
  selfSuspensionMonths : Nat
  /-- 自取得营业执照之日起无正当理由未开业：严格超过六个月才触发。 -/
  nonCommencementTrigger : Nat → Bool
  /-- 开业后自行停业连续六个月以上：含六个月本数。 -/
  selfSuspensionTrigger : Nat → Bool

@[legal_model] def article23Judgments : Article23Judgments where
  nonCommencementMonths := 6
  selfSuspensionMonths := 6
  nonCommencementTrigger := fun months => decide (6 < months)
  selfSuspensionTrigger := fun months => decide (6 ≤ months)

@[legal_model] def article23Model : LegalModel Article23Judgments :=
  ⟨{ source := article23Source, methods := [.literal]
     conclusion := "商业银行及其分支机构自取得营业执照之日起无正当理由超过六个月未开业的，或者开业后自行停业连续六个月以上的，由国务院银行业监督管理机构吊销其经营许可证，并予以公告。"
     scopeNote := "仅刻画第 23 条第二款两类吊销触发的六个月期限：前一分支“超过六个月”为严格大于，后一分支“连续六个月以上”为大于等于。是否具有正当理由、是否自行且连续停业、起止日期及吊销公告程序不在数值判定内。"
     assumptions := ["months 表示已届满的完整月数，未满一个月的部分不计入；两类分支分别比较，不将六个月折算为固定天数。"]
     externalFacts := ["取得营业执照之日、实际开业或停业的起止、未开业是否具有正当理由、停业是否自行且连续、已届满的完整月数、吊销及公告程序。"] },
   article23Judgments⟩

theorem non_commencement_months_value : article23Judgments.nonCommencementMonths = 6 := rfl
theorem self_suspension_months_value : article23Judgments.selfSuspensionMonths = 6 := rfl

theorem non_commencement_trigger_iff (months : Nat) :
    article23Judgments.nonCommencementTrigger months = true ↔ 6 < months := by
  simp [article23Judgments]

theorem self_suspension_trigger_iff (months : Nat) :
    article23Judgments.selfSuspensionTrigger months = true ↔ 6 ≤ months := by
  simp [article23Judgments]

theorem non_commencement_monotone (a b : Nat) (h : a ≤ b)
    (ha : article23Judgments.nonCommencementTrigger a = true) :
    article23Judgments.nonCommencementTrigger b = true := by
  have h1 : 6 < a := (non_commencement_trigger_iff a).1 ha
  exact (non_commencement_trigger_iff b).2 (Nat.lt_of_lt_of_le h1 h)

theorem self_suspension_monotone (a b : Nat) (h : a ≤ b)
    (ha : article23Judgments.selfSuspensionTrigger a = true) :
    article23Judgments.selfSuspensionTrigger b = true := by
  have h1 : 6 ≤ a := (self_suspension_trigger_iff a).1 ha
  exact (self_suspension_trigger_iff b).2 (Nat.le_trans h1 h)

/-- 未开业分支的六个月不含本数：五个月、六个月均不触发，七个月起触发。 -/
theorem non_commencement_boundary_witnesses :
    article23Judgments.nonCommencementTrigger 0 = false ∧
    article23Judgments.nonCommencementTrigger 5 = false ∧
    article23Judgments.nonCommencementTrigger 6 = false ∧
    article23Judgments.nonCommencementTrigger 7 = true ∧
    article23Judgments.nonCommencementTrigger 12 = true := by
  decide

/-- 自行停业分支的六个月含本数：五个月不触发，六个月起触发。 -/
theorem self_suspension_boundary_witnesses :
    article23Judgments.selfSuspensionTrigger 0 = false ∧
    article23Judgments.selfSuspensionTrigger 5 = false ∧
    article23Judgments.selfSuspensionTrigger 6 = true ∧
    article23Judgments.selfSuspensionTrigger 7 = true ∧
    article23Judgments.selfSuspensionTrigger 12 = true := by
  decide

/-- 同一“恰满六个月”在两类事实上结论相反，直接防止混用阈值。 -/
theorem six_month_boundary_diverges :
    article23Judgments.nonCommencementTrigger 6 = false ∧
    article23Judgments.selfSuspensionTrigger 6 = true := by
  decide

/-! ## 百分之五股份与变更审批触发 -/

theorem shareholding_percent_value : moduleJudgments.shareholdingPercent = 5 := rfl
theorem share_change_percent_value : moduleJudgments.shareChangePercent = 5 := rfl

theorem shareholding_iff (shares total : Nat) :
    moduleJudgments.shareholdingTrigger shares total = true ↔ 5 * total ≤ 100 * shares := by
  simp [moduleJudgments]

theorem change_iff (shares total : Nat) :
    moduleJudgments.changeTrigger shares total = true ↔ 5 * total ≤ 100 * shares := by
  simp [moduleJudgments]

theorem shareholding_monotone_shares (a b total : Nat) (h : a ≤ b)
    (ha : moduleJudgments.shareholdingTrigger a total = true) :
    moduleJudgments.shareholdingTrigger b total = true := by
  have h1 : 5 * total ≤ 100 * a := (shareholding_iff a total).1 ha
  exact (shareholding_iff b total).2 (Nat.le_trans h1 (Nat.mul_le_mul_left 100 h))

theorem shareholding_boundary_witnesses :
    moduleJudgments.shareholdingTrigger 5 100 = true ∧
    moduleJudgments.shareholdingTrigger 4 80 = true ∧
    moduleJudgments.shareholdingTrigger 5 101 = false := by
  decide

theorem change_and_shareholding_agree (shares total : Nat) :
    moduleJudgments.changeTrigger shares total = moduleJudgments.shareholdingTrigger shares total := by
  simp [moduleJudgments]

end CnLaw.Semantics.CommercialBankEntry
