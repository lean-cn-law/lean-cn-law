import CnLaw.Findings.AdminRegsZ3Discoveries
import CnLaw.Kernel.StatutoryHolidayCalendar
import CnLaw.Semantics.Administrative.Reconsideration.ApplicationPeriod
import CnLaw.Semantics.Procedural.CivilProcedurePart1.PeriodsServiceAndMediation

/-!
《特殊标志管理条例》第 8 条第 1 款第 3 项、第 12 条。复核线索 b802d0479565、e37a297a564c。
比较收到通知后 15 日的字面期限与《行政复议法》第 20 条第 1 款的通常 60 日。
两边都按第 88 条衔接《民事诉讼法》第 85 条计日，以便单独观察起点和末日的影响。
本专题限 2026 年 7 月 1 日起的规则，按已查明的日期比较期限，不判定受理结果。
-/

namespace CnLaw.Findings.SpecialSignReconsideration

open CnLaw.TimePeriod CnLaw.Organization
open CnLaw.Findings.AdminRegsZ3Discoveries
open CnLaw.Semantics.ReconsiderationApplicationPeriod
open CnLaw.Semantics.Procedural.CivilProcedurePart1.PeriodsServiceAndMediation

/-- 申请人对驳回通知不服、当事人对无效裁定不服。另三种程序仅作排除对照。 -/
inductive Step where
  | applicantChallengesRejection
  | partyChallengesRuling
  | authorityIssuesRejection
  | partyReplies
  | trademarkReexamination
  deriving DecidableEq, Repr

def isApplication : Step → Bool
  | .applicantChallengesRejection | .partyChallengesRuling => true
  | _ => false

/-- 收到通知日与依法确认知道或应当知道行为之日分别取证。
    ordinary 指经核实适用普通复议、救济告知完备、无期间障碍或更长法定期限，
    且第 21 条上限未截短本次期间。其他路径另查。 -/
structure Facts where
  step : Step
  received : Option Ymd
  known : Option Ymd
  ordinary : FactStatus

/-- 已排除该路径为 determined none。事实不明、无效日期或缺历分别保留原因。 -/
abbrev Due := TimeOutcome (Option Ymd)

def fromDate (sched : DaySchedule) (n : Nat) : Option Ymd → Due
  | none => .unknown .unverifiedFact
  | some d =>
    (computePeriodEnd d (.days n) .excludeStartDay .rolloverToNextWorkday sched).map some

def deadlines (sched : DaySchedule) (f : Facts) : Due × Due :=
  if isApplication f.step then
    (fromDate sched 15 f.received,
      match f.ordinary with
      | .established => fromDate sched 60 f.known
      | .undetermined => .unknown .unverifiedFact
      | .negated => .determined none)
  else (.determined none, .determined none)

/-- 两个末日之间相隔的自然日数，保留方向。 -/
def separation : Due × Due → Option Int
  | (.determined (some a), .determined (some b)) =>
    some ((b.toOrdinal : Int) - a.toOrdinal)
  | _ => none

/-- 只回答核对日是否落在两个已知末日的左开右闭区间。 -/
def inGap (sched : DaySchedule) (f : Facts) (day : Ymd) : Option Bool :=
  match deadlines sched f with
  | (.determined (some a), .determined (some b)) =>
    if day.valid then some (decide (a.toOrdinal < day.toOrdinal ∧ day.toOrdinal ≤ b.toOrdinal))
    else none
  | _ => none

theorem application_iff (s : Step) :
    isApplication s = true ↔ s = .applicantChallengesRejection ∨
      s = .partyChallengesRuling := by
  cases s <;> decide

/-- 两个起点和路径的证据相互独立。 -/
theorem deadlines_iff (sched : DaySchedule) (f : Facts) (a b : Ymd) :
    deadlines sched f = (.determined (some a), .determined (some b)) ↔
    (f.step = .applicantChallengesRejection ∨ f.step = .partyChallengesRuling) ∧
      f.ordinary = .established ∧ fromDate sched 15 f.received = .determined (some a) ∧
      fromDate sched 60 f.known = .determined (some b) := by
  rw [← application_iff]
  cases h : isApplication f.step <;> cases h' : f.ordinary <;> simp [deadlines, h, h']

theorem partial_information (sched : DaySchedule) (s : Step) (hs : isApplication s = true)
    (r k : Option Ymd) :
    deadlines sched ⟨s, r, k, .undetermined⟩ =
      (fromDate sched 15 r, .unknown .unverifiedFact) ∧
    deadlines sched ⟨s, r, k, .negated⟩ =
      (fromDate sched 15 r, .determined none) ∧
    deadlines sched ⟨s, none, k, .established⟩ =
      (.unknown .unverifiedFact, fromDate sched 60 k) ∧
    deadlines sched ⟨s, r, none, .established⟩ =
      (fromDate sched 15 r, .unknown .unverifiedFact) := by
  simp [deadlines, hs, fromDate]

/-- 只复用民诉法模型的届满日，不把申请日或交邮事实当作起点。 -/
theorem civil_deadline (f : Art85Facts) (n : Nat) (h : f.spec = .days n) :
    fromDate f.schedule n (some f.startDate) =
      (art85Model.expected f).computedDueDate.map some := by
  rw [(art85_period_computation_iff f).1, h]
  rfl

theorem first_workday {sched : DaySchedule} {start last : Ymd} {n : Nat}
    (h : fromDate sched (n + 1) (some start) = .determined (some last)) :
    start.valid = true ∧ last.valid = true ∧ sched last = .workday ∧
    start.toOrdinal + (n + 1) ≤ last.toOrdinal ∧
    ∀ x : Ymd, x.valid = true → start.toOrdinal + (n + 1) ≤ x.toOrdinal →
      x.toOrdinal < last.toOrdinal → sched x = .statutoryHoliday := by
  simp only [fromDate, computePeriodEnd, computeRawPeriodEnd] at h
  cases hv : start.valid with
  | false => simp [hv, TimeOutcome.map] at h
  | true =>
    cases hd : start.addDays? (n + 1) with
    | none => simp [hv, hd, TimeOutcome.map] at h
    | some raw =>
      cases ha : adjustForHoliday sched raw with
      | unknown reason => simp [hv, hd, ha, TimeOutcome.map] at h
      | determined result =>
        simp [hv, hd, ha, TimeOutcome.map] at h
        subst result
        obtain ⟨_, hl, hw, he, before⟩ := adjustForHoliday_sound ha
        rw [(addDays?_spec hd).2.2] at he before
        exact ⟨rfl, hl, hw, he, before⟩

/-- 对任意日期和日历，45 加起点差，加长端顺延，再减短端顺延。
    两个 Nat 减法都由首个工作日定理保证不截断。 -/
theorem separation_formula (sched : DaySchedule) (s : Step) (r k a b : Ymd)
    (h : deadlines sched ⟨s, some r, some k, .established⟩ =
      (.determined (some a), .determined (some b))) :
    separation (deadlines sched ⟨s, some r, some k, .established⟩) =
      some (45 + ((k.toOrdinal : Int) - r.toOrdinal) +
        ↑(b.toOrdinal - ordinaryDeadline k.toOrdinal) - ↑(a.toOrdinal - (r.toOrdinal + 15))) := by
  obtain ⟨_, _, ha, hb⟩ := (deadlines_iff _ _ _ _).mp h
  have sa := (first_workday (n := 14) (start := r) ha).2.2.2.1
  have sb := (first_workday (n := 59) (start := k) hb).2.2.2.1
  rw [h]
  simp only [separation, Option.some.injEq, ordinaryDeadline]
  omega

/-- 同日起算时，只有两端顺延天数相同才保持 45 日差。 -/
theorem forty_five_iff (sched : DaySchedule) (s : Step) (d a b : Ymd)
    (h : deadlines sched ⟨s, some d, some d, .established⟩ =
      (.determined (some a), .determined (some b))) :
    separation (deadlines sched ⟨s, some d, some d, .established⟩) = some 45 ↔
     b.toOrdinal - ordinaryDeadline d.toOrdinal = a.toOrdinal - (d.toOrdinal + 15) := by
  rw [separation_formula sched s d d a b h, Option.some.injEq]
  omega

/-- 同日起算且两个原始末日均无顺延时，与原有的相对日数对照一致。 -/
theorem unshifted_gap (sched : DaySchedule) (f : Facts) (d a b x : Ymd)
    (h : deadlines sched f = (.determined (some a), .determined (some b)))
    (ha : a.toOrdinal = d.toOrdinal + 15)
    (hb : b.toOrdinal = ordinaryDeadline d.toOrdinal) :
    inGap sched f x = some true ↔ x.valid = true ∧
      legacyAdminReg15DayTimely (x.toOrdinal - d.toOrdinal) = false ∧
      reconsiderArt20Timely (x.toOrdinal - d.toOrdinal) = true := by
  simp [inGap, h, ha, hb, ordinaryDeadline, legacyAdminReg15DayTimely, reconsiderArt20Timely]
  omega

/-- 国办发明电〔2025〕7 号第六、七项，限 2026 年 8 至 11 月。
    周末默认休息。调休补班日另列，超出范围返回缺历。 -/
def autumn2026 : AnnualHolidayEntry where
  targetYear := 2026
  rangeStart := ⟨2026, 8, 1⟩
  rangeEnd := ⟨2026, 11, 30⟩
  statutoryHolidays := [⟨2026, 9, 25⟩, ⟨2026, 9, 26⟩, ⟨2026, 9, 27⟩,
    ⟨2026, 10, 1⟩, ⟨2026, 10, 2⟩, ⟨2026, 10, 3⟩, ⟨2026, 10, 4⟩,
    ⟨2026, 10, 5⟩, ⟨2026, 10, 6⟩, ⟨2026, 10, 7⟩]
  workingWeekends := [⟨2026, 9, 20⟩, ⟨2026, 10, 10⟩]
  provenance := {
    documentNumber := "国办发明电〔2025〕7号"
    issuedDate := some ⟨2025, 11, 4⟩
    officialUrl := "https://www.beijing.gov.cn/zhengce/zhengcefagui/202511/t20251104_4258873.html"
  }

theorem calendar_controls :
    autumn2026.wellFormed = true ∧ autumn2026.hasOfficialProvenance = true ∧
    autumn2026.classify ⟨2026, 9, 20⟩ = .workday ∧
    autumn2026.classify ⟨2026, 9, 25⟩ = .statutoryHoliday ∧
    autumn2026.classify ⟨2026, 10, 10⟩ = .workday ∧
    autumn2026.classify ⟨2026, 10, 11⟩ = .statutoryHoliday ∧
    autumn2026.classify ⟨2026, 12, 1⟩ = .unknown := by
  decide +kernel

private def together (s : Step) (d : Ymd) : Facts :=
  ⟨s, some d, some d, .established⟩

/-- 9 月 17 日收到驳回通知，短端落在国庆假期。第 16 日仍未超过顺延后的短端。 -/
theorem rejection_short_rolls :
    let f := together .applicantChallengesRejection ⟨2026, 9, 17⟩
    let cal := autumn2026.classify
    deadlines cal f =
      (.determined (some ⟨2026, 10, 8⟩), .determined (some ⟨2026, 11, 16⟩)) ∧
    separation (deadlines cal f) = some 39 ∧
    inGap cal f ⟨2026, 10, 3⟩ = some false ∧
    inGap cal f ⟨2026, 10, 8⟩ = some false ∧
    inGap cal f ⟨2026, 10, 9⟩ = some true ∧
    inGap cal f ⟨2026, 11, 16⟩ = some true ∧
    inGap cal f ⟨2026, 11, 17⟩ = some false := by
  decide +kernel

/-- 8 月 3 日收到裁定通知，长端落在同一假期。第 61 日仍在两个末日之间。 -/
theorem ruling_long_rolls :
    let f := together .partyChallengesRuling ⟨2026, 8, 3⟩
    let cal := autumn2026.classify
    deadlines cal f =
      (.determined (some ⟨2026, 8, 18⟩), .determined (some ⟨2026, 10, 8⟩)) ∧
    separation (deadlines cal f) = some 51 ∧
    inGap cal f ⟨2026, 8, 18⟩ = some false ∧
    inGap cal f ⟨2026, 8, 19⟩ = some true ∧
    inGap cal f ⟨2026, 10, 3⟩ = some true ∧
    inGap cal f ⟨2026, 10, 9⟩ = some false := by
  decide +kernel

/-- 8 月 18 日收件。若有独立证据确认 8 月 10 日已经知悉，长端随知悉日变化。 -/
theorem proof_of_earlier_knowledge :
    let f := together .applicantChallengesRejection ⟨2026, 8, 18⟩
    let cal := autumn2026.classify
    deadlines cal f =
      (.determined (some ⟨2026, 9, 2⟩), .determined (some ⟨2026, 10, 19⟩)) ∧
    deadlines cal { f with known := some ⟨2026, 8, 10⟩ } =
      (.determined (some ⟨2026, 9, 2⟩), .determined (some ⟨2026, 10, 9⟩)) ∧
    deadlines cal { f with known := none } =
      (.determined (some ⟨2026, 9, 2⟩), .unknown .unverifiedFact) := by
  decide +kernel

theorem excluded_and_missing :
    let f := together .partyChallengesRuling ⟨2026, 11, 3⟩
    let cal := autumn2026.classify
    let out : Due × Due := (.determined none, .determined none)
    deadlines cal { f with step := .authorityIssuesRejection } = out ∧
    deadlines cal { f with step := .partyReplies } = out ∧
    deadlines cal { f with step := .trademarkReexamination } = out ∧
    deadlines cal f = (.determined (some ⟨2026, 11, 18⟩), .unknown .missingHolidayData) ∧
    inGap cal f ⟨2026, 11, 19⟩ = none ∧
    (deadlines (fun _ => .conflict) f).1 = .unknown .scheduleConflict ∧
    (deadlines cal { f with known := some ⟨2026, 9, 31⟩ }).2 = .unknown .invalidDate := by
  decide +kernel

end CnLaw.Findings.SpecialSignReconsideration
