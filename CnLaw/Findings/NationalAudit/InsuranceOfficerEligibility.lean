import CnLaw.Semantics.CivilCommercial.Company.DirectorsOfficersDuties
import CnLaw.Semantics.CivilCommercial.Insurance.CompanyFormationAndGovernance

/-!
民商法第 70 项 09e7fbb90618。保险公司首次申报拟任董事资格。
分别核对公司法（2018 年第 146 条、2023 年修订第 178 条）的债务项、
保险法（2015 年修正）第 81、82、94 条和银保监会令 2021 年第 6 号第 25 条第 4、10 项。
固定文本比较。是否动态转引、规章能否独立适用留待法学复核。
-/
namespace CnLaw.Findings.NationalAudit.InsuranceOfficerEligibility

open CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.CivilCommercial.CompanyLawPart2.DirectorsOfficersDuties
open CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint
open CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint.CompanyFormationAndGovernance

/-- 人民法院列入失信被执行人名单的证据。只因他事列名和事由待核分开记录。 -/
inductive Listing where
  | absent
  | otherOnly
  | thisDebt
  | reasonUnknown
  | unchecked
  deriving DecidableEq, Repr

def linked : Listing → FactStatus
  | .thisDebt => .established
  | .absent | .otherOnly => .negated
  | .reasonUnknown | .unchecked => .undetermined

/-- 未核对列名原因时能查到的名单信息。 -/
def listed : Listing → FactStatus
  | .absent => .negated
  | .unchecked => .undetermined
  | _ => .established

/-- debt 表示个人所负数额较大的债务到期未清偿。 -/
structure DebtItems where
  company2018 : FactStatus
  company2023 : FactStatus
  refusal2021 : FactStatus
  deriving DecidableEq, Repr

def debtItems (debt : FactStatus) (record : Listing) : DebtItems :=
  ⟨debt, debt.and (linked record), debt⟩

theorem new_debt_iff (d : FactStatus) (r : Listing) :
    (debtItems d r).company2023 = .established ↔
      d = .established ∧ r = .thisDebt := by
  cases d <;> cases r <;> decide

theorem definite_debt_split_iff (d : FactStatus) (r : Listing) :
    ((debtItems d r).company2018 = .established ∧
     (debtItems d r).company2023 = .negated ∧
     (debtItems d r).refusal2021 = .established) ↔
      d = .established ∧ (r = .absent ∨ r = .otherOnly) := by
  cases d <;> cases r <;> decide

theorem unresolved_debt_iff (d : FactStatus) (r : Listing) :
    (debtItems d r).company2023 = .undetermined ↔
      (d = .undetermined ∧ r = .thisDebt) ∨
      (d ≠ .negated ∧ (r = .reasonUnknown ∨ r = .unchecked)) := by
  cases d <;> cases r <;> decide

/-- 即使先查债务，再只查姓名，仍会把已排除或尚待核实的事由报成命中。 -/
theorem name_only_overstates_iff (d : FactStatus) (r : Listing) :
    (d.and (listed r) = .established ∧ (debtItems d r).company2023 ≠ .established) ↔
      d = .established ∧ (r = .otherOnly ∨ r = .reasonUnknown) := by
  cases d <;> cases r <;> decide

/-- 将整个第 5 项传给既有公司法模型。其余事由均已排除，日期字段均不触发。
    已在任与否另行核对。本例固定为首次拟任。 -/
def companyFacts (day : Ymd) (fifth : FactStatus) : Art178DisqualificationFacts :=
  {
    checkDate := day
    lacksOrLimitedCivilCapacity := .negated
    hasEconomicOrPoliticalRightsSentence := .negated
    sentenceCompletionDate := day
    wasSentencedToProbation := .negated
    probationCompletionDate := day
    personallyLiableForBankruptcy := .negated
    bankruptcyLiquidationEndDate := day
    legalRepLiableForRevocationOrClosure := .negated
    revocationOrClosureDate := day
    listedAsDishonestJudgmentDebtor := fifth
    alreadyInOffice := .negated }

def companyScreen (day : Ymd) (fifth : FactStatus) : Art178Outcome :=
  art178Evaluate (companyFacts day fifth)

theorem company_screen (day : Ymd) (fifth : FactStatus) :
    companyScreen day fifth = ⟨fifth, fifth, .negated⟩ := by
  cases fifth <;> rfl

/-- 保险法第 82 条的公司法输入采用哪一版，由复核者指定。排除执业资格吊销。
    取消资格这一项固定为金融机构董事因违法违纪被金融监管部门取消任职资格。 -/
def insuranceScreen (company cancelled : FactStatus) (start day : Ymd) : FactStatus :=
  art82OfficerDisqualified.expected ⟨company, cancelled, .negated, start, day⟩

theorem no_cancellation (company : FactStatus) (start day : Ymd) :
    insuranceScreen company .negated start day = company := by
  cases company <;> rfl

theorem company_masks_dates (cancelled : FactStatus) (start day : Ymd) :
    insuranceScreen .established cancelled start day = .established := by
  rfl

/-- 在无取消资格事实时，第 82 条的公司法输入改变结论的全部条件。 -/
theorem reference_reading_split_iff (d : FactStatus) (r : Listing) (day : Ymd) :
    let items := debtItems d r
    (insuranceScreen items.company2018 .negated day day = .established ∧
      insuranceScreen (companyScreen day items.company2023).disqualified
        .negated day day = .negated) ↔
      d = .established ∧ (r = .absent ∨ r = .otherOnly) := by
  simp only [no_cancellation, company_screen]
  cases d <;> cases r <;> decide

/-- 保险法第 81 条其他三项已具备。即使两处禁任均未命中，仍要单查核准文件。 -/
theorem approval_still_required (evidence : FactStatus) :
    art81OfficerQualification.expected
      ⟨.established, .established, .established, evidence⟩ = evidence := by
  cases evidence <;> rfl

/-- 第 94 条的特别规定是否覆盖所查事项是外部判断。条号变化没有提供这个事实。 -/
theorem fallback_needs_scope (special : FactStatus) :
    art94CompanyLawFallback.expected ⟨.established, special⟩ =
      ⟨special, special.not⟩ := by
  cases special <;> rfl

/-- 重放初筛的贪污罪例。假定刑罚执行期满整一年，未宣告缓刑。
    分别将旧法第 2 项的期间和新法第 178 条的实际计算送入第 82 条。 -/
theorem original_case_still_caught :
    let release : Ymd := ⟨2025, 8, 15⟩
    let day : Ymd := ⟨2026, 8, 15⟩
    let f := { companyFacts day .negated with
      hasEconomicOrPoliticalRightsSentence := .established
      sentenceCompletionDate := release }
    insuranceScreen (withinYearsStatus release day 5) .negated day day = .established ∧
    insuranceScreen (art178Evaluate f).disqualified .negated day day = .established := by
  decide +kernel

/-- 已确认一次取消资格。只比较期满日及其后，处分期内另查。
    期满日缺失、日期非法、期满早于取消或核查早于期满时保留待核。 -/
def fromExpiry (start : Ymd) (expiry : Option Ymd) (day : Ymd) : FactStatus :=
  match expiry with
  | none => .undetermined
  | some stop =>
    if start.valid ∧ stop.valid ∧ day.valid ∧
        start.toOrdinal ≤ stop.toOrdinal ∧ stop.toOrdinal ≤ day.toOrdinal then
      withinYearsStatus stop day 5
    else .undetermined

/-- 只改起算点。第 82 条按取消日核对，公司法各项已排除。 -/
def fromCancellation (start day : Ymd) : FactStatus :=
  insuranceScreen .negated .established start day

theorem cancellation_window (start day : Ymd) :
    fromCancellation start day = withinYearsStatus start day 5 := by
  change FactStatus.or .negated (FactStatus.and .established _) = _
  rw [FactStatus.negated_or, FactStatus.established_and]

theorem missing_expiry (start day : Ymd) :
    fromExpiry start none day = .undetermined := by
  rfl

theorem expiry_requires_evidence (start stop day : Ymd)
    (h : fromExpiry start (some stop) day ≠ .undetermined) :
    start.valid ∧ stop.valid ∧ day.valid ∧
      start.toOrdinal ≤ stop.toOrdinal ∧ stop.toOrdinal ≤ day.toOrdinal := by
  simp only [fromExpiry] at h
  split at h
  · assumption
  · contradiction

/-- 期满日和取消日重合时，两项在比较范围内同步变化。 -/
theorem same_anchor (start day : Ymd) (hs : start.valid) (hd : day.valid)
    (hle : start.toOrdinal ≤ day.toOrdinal) :
    fromCancellation start day = fromExpiry start (some start) day := by
  simp [fromExpiry, cancellation_window, hs, hd, hle]

/-- 给出任意两个合法的第五周年日。取消项已过而期满项仍在窗口内的精确区间。 -/
theorem separated_iff (start stop day first last : Ymd)
    (hs : start.valid) (he : stop.valid) (hd : day.valid)
    (hse : start.toOrdinal ≤ stop.toOrdinal) (hed : stop.toOrdinal ≤ day.toOrdinal)
    (hf : start.addYearsClamped? 5 = some first)
    (hl : stop.addYearsClamped? 5 = some last) :
    (fromCancellation start day = .negated ∧ fromExpiry start (some stop) day = .established) ↔
      first.toOrdinal < day.toOrdinal ∧ day.toOrdinal ≤ last.toOrdinal := by
  have hsd := Nat.le_trans hse hed
  have h : fromExpiry start (some stop) day = withinYearsStatus stop day 5 := by
    simp [fromExpiry, hs, he, hd, hse, hed]
  rw [cancellation_window, h, withinYearsStatus_neg, withinYearsStatus_est]
  simp [hf, hl, hd, hsd, hed]

def august (year day : Nat) : Ymd := ⟨year, 8, day⟩

def pair (day : Ymd) : FactStatus × FactStatus :=
  let start := august 2022 15
  (fromCancellation start day, fromExpiry start (some (august 2024 15)) day)

theorem anniversary_checks :
    pair (august 2027 15) = (.established, .established) ∧
    pair (august 2027 16) = (.negated, .established) ∧
    pair (august 2029 15) = (.negated, .established) ∧
    pair (august 2029 16) = (.negated, .negated) := by
  decide +kernel

/-- 例中核查日严格落在两个周年日之间，改成不含周年日也不影响这一天。 -/
theorem strictly_between :
    (august 2022 15).addYearsClamped? 5 = some (august 2027 15) ∧
    (august 2024 15).addYearsClamped? 5 = some (august 2029 15) ∧
    (august 2027 15).toOrdinal < (august 2027 16).toOrdinal ∧
    (august 2027 16).toOrdinal < (august 2029 15).toOrdinal := by
  decide +kernel

theorem leap_expiry :
    fromExpiry (august 2022 15) (some ⟨2024, 2, 29⟩) ⟨2029, 2, 28⟩ = .established ∧
    fromExpiry (august 2022 15) (some ⟨2024, 2, 29⟩) ⟨2029, 3, 1⟩ = .negated ∧
    fromExpiry (august 2022 15) (some ⟨2023, 2, 29⟩) ⟨2029, 3, 1⟩ = .undetermined := by
  decide +kernel

end CnLaw.Findings.NationalAudit.InsuranceOfficerEligibility
