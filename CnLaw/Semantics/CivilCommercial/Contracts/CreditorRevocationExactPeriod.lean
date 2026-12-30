import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.StatutoryHolidayCalendar
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.CivilCommercial.Contracts.CreditorRevocation
import CnLaw.Semantics.Shared.StatutoryTimePeriodBridge

/-!
# 民法典第 541 条债权人撤销权一年/五年双除斥期间精确公历入口（独立分支短路）

本模块处理 `#2260` 第 4 项（`CnLaw/Semantics/CivilCommercial/Contracts/CreditorRevocation.lean`）：
旧模块以 `365/1825` 日平年整日近似第 541 条的一年相对期间与五年绝对期间；`#1773` 的
`StatutoryTimePeriodBridge.evaluateCreditorRevocationExact` 已给出精确公历入口并在 `#1868` 补齐
`knownDay = none` 的失效关闭。本模块不改动旧模块与共享桥的公开签名，新增以多年度法定节假日历
`StatutoryHolidayCalendar` 为输入、并补齐「独立分支短路」的精确入口 `evaluateCreditorRevocationExactPeriod`：

1. **两路独立**：第 541 条一年相对期间（自知道或应当知道撤销事由之日）与五年绝对期间（自债务人
   行为发生之日）各自独立；任一路已计算出明确届满日且行使日晚于该末日，即足以认定撤销权消灭——
   另一路缺日历数据（`.missingHolidayData`）或缺失行为日（`actDay = none`）不得把已成立的
   `.extinguished` 降级为 `.unknown` / `.undetermined`（与 `#2331` 审查确认的第 152、621 条
   「独立分支优先」原则一致）；
2. **仍须两路齐全才可判及时**：五年上限内、一年期未独立届满且缺少知悉日时保持 fail-closed
   `.undetermined`（不静默判 `.timely`）；所需的某一路日历缺失或通知冲突时返回对应
   `.unknown` 原因；
3. **非法日期优先**：行使日或所给行为日/知悉日非法返回 `.unknown .invalidDate`；行使日早于
   行为日，或知悉日早于行为日、行使日早于知悉日，按既有两个入口口径返回 `.determined .undetermined`；
4. **除斥期间不适用中止中断**（第 199 条）：本入口不接受任何中止/中断事件。

本模块不建模第 538–540 条债权人撤销权成立要件、相对人主观要件与行使范围，这些仍由
`CnLaw.Semantics.CreditorRevocation` 承载。
-/

namespace CnLaw.Semantics.CreditorRevocationExactPeriod

open CnLaw CnLaw.LawSource CnLaw.LegalModel
open CnLaw.TimePeriod
open CnLaw.Semantics.CreditorRevocation
open CnLaw.Semantics.StatutoryTimePeriodBridge (CreditorRevocationExactInput)

/-- 第 541 条精确公历入口（多年度节假日历版，含独立分支短路）。输入同
`CreditorRevocationExactInput`（行为日、知悉日、行使日均为可选日期）：任一已知且已独立届满的
期间（一年相对期间或五年绝对期间）即判 `.extinguished`；两路齐全且均未届满判 `.timely`；
缺知悉日且未超五年上限判 `.undetermined`；所需日历缺失/冲突按对应 `.unknown` 原因失效关闭。 -/
@[legal_model] def evaluateCreditorRevocationExactPeriod
    (cal : StatutoryHolidayCalendar) (inp : CreditorRevocationExactInput) :
    TimeOutcome RevocationPeriodStatus :=
  match inp.exerciseDay with
  | none => .determined .unexercised
  | some e =>
    if !e.valid then .unknown .invalidDate
    else if (match inp.actDay with | some a => !a.valid | none => false) then
      .unknown .invalidDate
    else if (match inp.knownDay with | some k => !k.valid | none => false) then
      .unknown .invalidDate
    else if (match inp.actDay with | some a => e.lt a | none => false) then
      .determined .undetermined
    else if (match inp.actDay, inp.knownDay with
             | some a, some k => k.lt a
             | _, _ => false) then
      .determined .undetermined
    else if (match inp.knownDay with | some k => e.lt k | none => false) then
      .determined .undetermined
    else
      match inp.actDay, inp.knownDay with
      | some a, some k =>
        match cal.computePeriodEnd a (.years 5) .excludeStartDay inp.holidayPolicy,
              cal.computePeriodEnd k (.years 1) .excludeStartDay inp.holidayPolicy with
        | .determined fiveEnd, .determined oneEnd =>
          if fiveEnd.lt e then .determined .extinguished
          else
            let effEnd := minYmd oneEnd fiveEnd
            .determined (if e.le effEnd then .timely else .extinguished)
        | .determined fiveEnd, .unknown r =>
          if fiveEnd.lt e then .determined .extinguished else .unknown r
        | .unknown r, .determined oneEnd =>
          if oneEnd.lt e then .determined .extinguished else .unknown r
        | .unknown r, .unknown _ => .unknown r
      | some a, none =>
        match cal.computePeriodEnd a (.years 5) .excludeStartDay inp.holidayPolicy with
        | .determined fiveEnd =>
          .determined (if e.le fiveEnd then .undetermined else .extinguished)
        | .unknown r => .unknown r
      | none, some k =>
        match cal.computePeriodEnd k (.years 1) .excludeStartDay inp.holidayPolicy with
        | .determined oneEnd =>
          if oneEnd.lt e then .determined .extinguished else .determined .undetermined
        | .unknown r => .unknown r
      | none, none => .determined .undetermined

@[legal_source] def civilCodeArt541ExactPeriodSource : SourceText :=
  SourceText.inEdition ⟨"cn_03_001", "2021-01-01"⟩ (.ordinary 541) "1"
    "撤销权自债权人知道或者应当知道撤销事由之日起一年内行使。自债务人的行为发生之日起五年内没有行使撤销权的，该撤销权消灭。"

@[legal_model] def art541ExactPeriodModel :
    LegalModel (StatutoryHolidayCalendar → CreditorRevocationExactInput → TimeOutcome RevocationPeriodStatus) :=
  ⟨{ source := civilCodeArt541ExactPeriodSource, methods := [.literal]
     conclusion := "公历一年相对期间与五年绝对期间各自独立：任一路已确定届满且行使日晚于其届满日即归消灭，不因另一路缺日历或缺失行为日而降级为未定；两路齐全且均未届满判及时，缺知悉日且未超五年上限保持未定。"
     scopeNote := "仅核算第 541 条双除斥期间公历核算（第 199 条不适用中止中断延长），不含第 538–540 条撤销权实体要件。"
     assumptions := ["knownDay = none 表示知悉日缺失或证据不足；行使当日始知悉应传入 some exerciseDay。"]
     externalFacts := ["多年度法定节假日日历表、债务人行为发生日、债权人知道或应当知道撤销事由日、撤销权行使日。"] },
    evaluateCreditorRevocationExactPeriod⟩

@[legal_source] def civilCodeArt199ExactPeriodSource : SourceText :=
  SourceText.inEdition ⟨"cn_03_001", "2021-01-01"⟩ (.ordinary 199) "1"
    "法律规定或者当事人约定的撤销权、解除权等权利的存续期间，除法律另有规定外，自权利人知道或者应当知道权利产生之日起计算，不适用有关诉讼时效中止、中断和延长的规定。存续期间届满，撤销权、解除权等权利消灭。"

/-- 纯公历序数辅助：`Ymd.le` 为假时右参数序数不大于左参数。 -/
@[legal_auxiliary "纯公历序数比较辅助：Ymd.le 为假时右参数序数不大于左参数"]
private theorem ymd_ordinal_le_of_not_le {a b : Ymd} (ha : a.valid = true) (hb : b.valid = true)
    (h : a.le b = false) : b.toOrdinal ≤ a.toOrdinal := by
  unfold Ymd.le at h
  have h' : (a == b) = false ∧ a.lt b = false := by simpa using h
  rcases h' with ⟨hbeq, hlt⟩
  have hnot : ¬ a.toOrdinal < b.toOrdinal := by
    intro hlt'
    have h1 := (toOrdinal_lt_iff ha hb).mp hlt'
    rw [hlt] at h1
    exact Bool.false_ne_true h1
  exact Nat.le_of_not_lt hnot

/-- 纯公历序数辅助：序数严格小于时对应 `Ymd.le` 为假。 -/
@[legal_auxiliary "纯公历序数比较辅助：右参数序数严格小于左参数时 Ymd.le 为假"]
private theorem ymd_le_false_of_lt_ordinal {x y : Ymd} (hx : x.valid = true) (hy : y.valid = true)
    (h : y.toOrdinal < x.toOrdinal) : x.le y = false := by
  unfold Ymd.le
  have hne : (x == y) = false := by
    apply beq_false_of_ne
    intro heq; subst heq; omega
  have hltf : x.lt y = false := by
    cases h1 : x.lt y
    · rfl
    · have := (toOrdinal_lt_iff hx hy).mpr h1; omega
  simp [hne, hltf]

/-- 全称独立分支定理（第 541 条第 1 句 + 第 199 条）：行为日、知悉日、行使日均合法且时序一致时，
只要一年相对期间自 `knownDay` 起已独立计算届满且行使日晚于该届满日，无论五年绝对期间的日历
是否覆盖、结果如何，均判 `.determined .extinguished`。 -/
theorem creditor_revocation_exact_period_one_year_expired_independent_of_five_year
    {cal : StatutoryHolidayCalendar} {a k e oneEnd : Ymd} {policy : HolidayPolicy}
    (ha : a.valid = true) (hk : k.valid = true) (he : e.valid = true)
    (hea : e.lt a = false) (hka : k.lt a = false) (hek : e.lt k = false)
    (hone : cal.computePeriodEnd k (.years 1) .excludeStartDay policy = .determined oneEnd)
    (hexp : oneEnd.lt e = true) :
    evaluateCreditorRevocationExactPeriod cal ⟨some a, some k, some e, policy⟩ =
      .determined .extinguished := by
  unfold evaluateCreditorRevocationExactPeriod
  simp only [he, hk, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hea,
    hka, hek]
  cases h5 : cal.computePeriodEnd a (.years 5) .excludeStartDay policy with
  | unknown r =>
    simp only [hone]
    simp [hexp]
  | determined fiveEnd =>
    by_cases hfive : fiveEnd.lt e = true
    · simp only [hone, hfive, ↓reduceIte]
    · simp only [hone, hfive, Bool.false_eq_true, ↓reduceIte]
      have h1v : oneEnd.valid = true := computePeriodEnd_valid hone
      have h5v : fiveEnd.valid = true := computePeriodEnd_valid h5
      have hminV : (minYmd oneEnd fiveEnd).valid = true := by
        unfold minYmd
        split
        · exact h1v
        · exact h5v
      have h1lt : oneEnd.toOrdinal < e.toOrdinal := (toOrdinal_lt_iff h1v he).mpr hexp
      have hminle : (minYmd oneEnd fiveEnd).toOrdinal ≤ oneEnd.toOrdinal := by
        unfold minYmd
        by_cases hle : oneEnd.le fiveEnd = true
        · simp only [hle, ↓reduceIte]
          exact Nat.le_refl _
        · simp only [hle, Bool.false_eq_true, ↓reduceIte]
          have hlef : oneEnd.le fiveEnd = false := by
            cases h : oneEnd.le fiveEnd <;> simp_all
          exact ymd_ordinal_le_of_not_le h1v h5v hlef
      have hnotle : e.le (minYmd oneEnd fiveEnd) = false :=
        ymd_le_false_of_lt_ordinal he hminV (by omega)
      simp [hnotle]

/-- 全称独立分支定理（第 541 条第 1 句）：行为日缺失（`actDay = none`）时，只要知悉日合法、行使日
不早于知悉日，且自 `knownDay` 起的一年相对期间已独立届满、行使日晚于该届满日，仍判
`.determined .extinguished`，不因行为日缺失而退回未定。 -/
theorem creditor_revocation_exact_period_one_year_expired_without_act_day
    {cal : StatutoryHolidayCalendar} {k e oneEnd : Ymd} {policy : HolidayPolicy}
    (hk : k.valid = true) (he : e.valid = true) (hek : e.lt k = false)
    (hone : cal.computePeriodEnd k (.years 1) .excludeStartDay policy = .determined oneEnd)
    (hexp : oneEnd.lt e = true) :
    evaluateCreditorRevocationExactPeriod cal ⟨none, some k, some e, policy⟩ =
      .determined .extinguished := by
  unfold evaluateCreditorRevocationExactPeriod
  simp only [he, hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hek, hone, hexp]

/-- 全称失效关闭定理（第 541 条第 1 句）：行为日缺失（`actDay = none`）、知悉日与行使日合法且行使日
不早于知悉日（时序不倒置）时，自 `knownDay` 起的一年相对期间计算缺日历数据或通知冲突
（`.unknown r`，`r` 为任意 `TimeUnknownReason`，含 `.missingHolidayData`、`.scheduleConflict`），
公开入口原样传播 `.unknown r`，不抹成一般待核 `.determined .undetermined`。

前提可达性：`k.valid`、`e.valid`、`e.lt k = false` 等前提由缺历、冲突两条 `decide` 对照见证具体
实例化（见 `..._missing_holiday_data_witness`、`..._schedule_conflict_witness`），前提非空真。 -/
theorem creditor_revocation_exact_period_missing_act_day_one_year_unknown_propagates
    {cal : StatutoryHolidayCalendar} {k e : Ymd} {policy : HolidayPolicy}
    {r : TimeUnknownReason}
    (hk : k.valid = true) (he : e.valid = true) (hek : e.lt k = false)
    (hone : cal.computePeriodEnd k (.years 1) .excludeStartDay policy = .unknown r) :
    evaluateCreditorRevocationExactPeriod cal ⟨none, some k, some e, policy⟩ = .unknown r := by
  unfold evaluateCreditorRevocationExactPeriod
  simp only [he, hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hek, hone]

/-- 全称必要条件定理（fail-closed 否定方向）：公开入口只有在行为日、知悉日、行使日三者均已提供、
均合法且时序一致（行使日不早于行为日与知悉日、知悉日不早于行为日）时，才可能返回
`.determined .timely`。因此缺少任一日、非法日期或时序倒置均不得静默判及时；前提非空真由本模块
`..._one_year_deadline_witness` 的 `.determined .timely` 输出见证具体实例化。 -/
theorem creditor_revocation_exact_period_timely_requires_complete_facts
    {cal : StatutoryHolidayCalendar} {inp : CreditorRevocationExactInput}
    (h : evaluateCreditorRevocationExactPeriod cal inp = .determined .timely) :
    ∃ a k e : Ymd, inp.actDay = some a ∧ inp.knownDay = some k ∧ inp.exerciseDay = some e ∧
      a.valid = true ∧ k.valid = true ∧ e.valid = true ∧
      e.lt a = false ∧ k.lt a = false ∧ e.lt k = false := by
  unfold evaluateCreditorRevocationExactPeriod at h
  repeat (split at h <;> simp_all)
  all_goals
    split at h
    · split at h <;> simp_all
    · simp_all

/-- 全称失效关闭定理：五年绝对期间已确定且行使日未超出时，若知悉日缺失（`knownDay = none`），
一年相对期间无法核验，仍保持 `.determined .undetermined`，不静默判 `.timely`。 -/
theorem creditor_revocation_exact_period_missing_known_day_within_five_years_undetermined
    {cal : StatutoryHolidayCalendar} {a e fiveEnd : Ymd} {policy : HolidayPolicy}
    (ha : a.valid = true) (he : e.valid = true) (hea : e.lt a = false)
    (hfive : cal.computePeriodEnd a (.years 5) .excludeStartDay policy = .determined fiveEnd)
    (hwithin : e.le fiveEnd = true) :
    evaluateCreditorRevocationExactPeriod cal ⟨some a, none, some e, policy⟩ =
      .determined .undetermined := by
  unfold evaluateCreditorRevocationExactPeriod
  simp only [he, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hea, hfive, hwithin]

/-- 全称失效关闭定理：五年绝对期间计算缺日历数据（`.unknown r`）且知悉日缺失时，原样传播
`.unknown r`。 -/
theorem creditor_revocation_exact_period_missing_known_day_five_year_unknown
    {cal : StatutoryHolidayCalendar} {a e : Ymd} {policy : HolidayPolicy} {r : TimeUnknownReason}
    (ha : a.valid = true) (he : e.valid = true) (hea : e.lt a = false)
    (hfive : cal.computePeriodEnd a (.years 5) .excludeStartDay policy = .unknown r) :
    evaluateCreditorRevocationExactPeriod cal ⟨some a, none, some e, policy⟩ = .unknown r := by
  unfold evaluateCreditorRevocationExactPeriod
  simp only [he, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hea, hfive]

/-- 全称独立分支定理（第 541 条第 2 句）：行为日、知悉日、行使日均合法且时序一致时，只要五年
绝对期间自 `actDay` 起已独立计算届满且行使日晚于该届满日，而一年相对期间计算返回未知
（含缺历 `.missingHolidayData`、通知冲突 `.scheduleConflict` 等任意 `r`），五年期已独立届满仍判
`.determined .extinguished`，不因一年期数据缺失而降级。 -/
theorem creditor_revocation_exact_period_five_year_expired_independent_of_one_year
    {cal : StatutoryHolidayCalendar} {a k e fiveEnd : Ymd} {policy : HolidayPolicy}
    {r : TimeUnknownReason}
    (ha : a.valid = true) (hk : k.valid = true) (he : e.valid = true)
    (hea : e.lt a = false) (hka : k.lt a = false) (hek : e.lt k = false)
    (hfive : cal.computePeriodEnd a (.years 5) .excludeStartDay policy = .determined fiveEnd)
    (hone : cal.computePeriodEnd k (.years 1) .excludeStartDay policy = .unknown r)
    (hexp : fiveEnd.lt e = true) :
    evaluateCreditorRevocationExactPeriod cal ⟨some a, some k, some e, policy⟩ =
      .determined .extinguished := by
  unfold evaluateCreditorRevocationExactPeriod
  simp only [he, hk, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hea, hka, hek]
  simp only [hfive, hone, hexp, ↓reduceIte]

/-- 全称独立分支定理（第 541 条第 2 句）：行为日合法、知悉日缺失（`knownDay = none`）时，只要五年
绝对期间自 `actDay` 起已独立计算届满且行使日晚于该届满日，仍判 `.determined .extinguished`，
不因一年相对期间无法核验而退回未定。 -/
theorem creditor_revocation_exact_period_five_year_expired_without_known_day
    {cal : StatutoryHolidayCalendar} {a e fiveEnd : Ymd} {policy : HolidayPolicy}
    (ha : a.valid = true) (he : e.valid = true) (hea : e.lt a = false)
    (hfive : cal.computePeriodEnd a (.years 5) .excludeStartDay policy = .determined fiveEnd)
    (hexp : fiveEnd.lt e = true) :
    evaluateCreditorRevocationExactPeriod cal ⟨some a, none, some e, policy⟩ =
      .determined .extinguished := by
  unfold evaluateCreditorRevocationExactPeriod
  simp only [he, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hea, hfive]
  have h5v : fiveEnd.valid = true := computePeriodEnd_valid hfive
  have hnotle : e.le fiveEnd = false :=
    ymd_le_false_of_lt_ordinal he h5v ((toOrdinal_lt_iff h5v he).mpr hexp)
  simp [hnotle]

/-- 合成见证日历条目：2000-01-01..2024-12-31 全部按工作日处理（`weekendsAreHolidays := false`，
无休假日），覆盖 2020–2021 年的一月期计算、不覆盖 2025 年五年期届满日。仅用于边界见证，非真实
法定节假日数据。 -/
@[legal_auxiliary "见证用合成全工作日日历条目（2000–2024）：非真实法定节假日数据，仅用于边界测试"]
def revocationWitnessEntry : AnnualHolidayEntry := {
  targetYear := 2000
  rangeStart := ⟨2000, 1, 1⟩
  rangeEnd := ⟨2024, 12, 31⟩
  statutoryHolidays := []
  workingWeekends := []
  weekendsAreHolidays := false
  provenance := { documentNumber := "synthetic-witness-fixture"
                  officialUrl := "https://example.invalid/synthetic-witness"
                  publicDomainOfficialNotice := false }
}

/-- 合成见证日历（2000–2024 全工作日，非真实法定节假日数据）。 -/
@[legal_auxiliary "见证用合成全工作日日历（2000–2024）：非真实法定节假日数据，仅用于边界测试"]
def revocationWitnessCalendar : StatutoryHolidayCalendar :=
  { calendarId := "synthetic-all-workday-2000-2024"
    entries := [revocationWitnessEntry] }

/-- 合成见证日历条目：2000-01-01..2025-12-31 全部按工作日处理（合成数据，仅用于边界见证）。 -/
@[legal_auxiliary "见证用合成全工作日日历条目（2000–2025）：非真实法定节假日数据，仅用于边界测试"]
def revocationWitnessEntry2025 : AnnualHolidayEntry := {
  targetYear := 2000
  rangeStart := ⟨2000, 1, 1⟩
  rangeEnd := ⟨2025, 12, 31⟩
  statutoryHolidays := []
  workingWeekends := []
  weekendsAreHolidays := false
  provenance := { documentNumber := "synthetic-witness-fixture"
                  officialUrl := "https://example.invalid/synthetic-witness"
                  publicDomainOfficialNotice := false }
}

/-- 合成见证日历（2000–2025 全工作日，非真实法定节假日数据）。 -/
@[legal_auxiliary "见证用合成全工作日日历（2000–2025）：非真实法定节假日数据，仅用于边界测试"]
def revocationWitnessCalendar2025 : StatutoryHolidayCalendar :=
  { calendarId := "synthetic-all-workday-2000-2025"
    entries := [revocationWitnessEntry2025] }

/-- 合成见证日历条目：2000-01-01..2026-03-31 全部按工作日处理（`weekendsAreHolidays := false`，
无休假日），覆盖 2026-03-01 五年期届满日、不覆盖 2026-09-15 一年期届满日。仅用于边界见证，
非真实法定节假日数据。 -/
@[legal_auxiliary "见证用合成全工作日日历条目（2000–2026-03-31）：非真实法定节假日数据，仅用于边界测试"]
def revocationWitnessEntry2026 : AnnualHolidayEntry := {
  targetYear := 2000
  rangeStart := ⟨2000, 1, 1⟩
  rangeEnd := ⟨2026, 3, 31⟩
  statutoryHolidays := []
  workingWeekends := []
  weekendsAreHolidays := false
  provenance := { documentNumber := "synthetic-witness-fixture"
                  officialUrl := "https://example.invalid/synthetic-witness"
                  publicDomainOfficialNotice := false }
}

/-- 合成见证日历（2000–2026-03-31 全工作日，非真实法定节假日数据）。 -/
@[legal_auxiliary "见证用合成全工作日日历（2000–2026-03-31）：非真实法定节假日数据，仅用于边界测试"]
def revocationWitnessCalendar2026 : StatutoryHolidayCalendar :=
  { calendarId := "synthetic-all-workday-2000-2026-03-31"
    entries := [revocationWitnessEntry2026] }

/-- 合成冲突见证条目一：将 `2025-03-10` 记载为法定休假日（合成数据，仅用于通知冲突见证）。 -/
@[legal_auxiliary "见证用冲突合成条目一（2025-03-10 记为休假日）：非真实法定节假日数据，仅用于冲突测试"]
def revocationConflictEntryHoliday : AnnualHolidayEntry := {
  targetYear := 2025
  rangeStart := ⟨2025, 3, 9⟩
  rangeEnd := ⟨2025, 3, 11⟩
  statutoryHolidays := [⟨2025, 3, 10⟩]
  workingWeekends := []
  weekendsAreHolidays := false
  provenance := { documentNumber := "synthetic-witness-fixture"
                  officialUrl := "https://example.invalid/synthetic-witness"
                  publicDomainOfficialNotice := false }
}

/-- 合成冲突见证条目二：同一区间内 `2025-03-10` 不记休假日（按工作日处理），与条目一分类相反。 -/
@[legal_auxiliary "见证用冲突合成条目二（2025-03-10 记为工作日）：非真实法定节假日数据，仅用于冲突测试"]
def revocationConflictEntryWorkday : AnnualHolidayEntry := {
  targetYear := 2025
  rangeStart := ⟨2025, 3, 9⟩
  rangeEnd := ⟨2025, 3, 11⟩
  statutoryHolidays := []
  workingWeekends := []
  weekendsAreHolidays := false
  provenance := { documentNumber := "synthetic-witness-fixture"
                  officialUrl := "https://example.invalid/synthetic-witness"
                  publicDomainOfficialNotice := false }
}

/-- 合成冲突见证日历：两条目在 `2025-03-10` 分类相反（休假日 vs 工作日），合并为 `.conflict`。 -/
@[legal_auxiliary "见证用合成冲突日历（2025-03-10 通知冲突）：非真实法定节假日数据，仅用于冲突测试"]
def revocationConflictCalendar : StatutoryHolidayCalendar :=
  { calendarId := "synthetic-schedule-conflict-2025-03-10"
    entries := [revocationConflictEntryHoliday, revocationConflictEntryWorkday] }

/-- 见证（独立分支短路）：行为日 `2020-01-01`、知悉日 `2020-01-02`、行使日 `2025-06-01`；
五年绝对期间届满日 `2025-01-01` 落在 2024 年之外（缺日历数据 `.missingHolidayData`），但一年
相对期间 `2021-01-02` 已独立届满，仍判 `.determined .extinguished`。 -/
theorem creditor_revocation_exact_period_one_year_short_circuit_witness :
    evaluateCreditorRevocationExactPeriod revocationWitnessCalendar
      ⟨some ⟨2020, 1, 1⟩, some ⟨2020, 1, 2⟩, some ⟨2025, 6, 1⟩, .rolloverToNextWorkday⟩ =
        .determined .extinguished := by
  decide

/-- 见证（行为日缺失时的独立分支）：行为日缺失（`none`），知悉日 `2020-01-02`、行使日
`2023-06-01`，自知道日起一年相对期间已于 `2021-01-02` 届满，判 `.determined .extinguished`。 -/
theorem creditor_revocation_exact_period_missing_act_day_witness :
    evaluateCreditorRevocationExactPeriod revocationWitnessCalendar
      ⟨none, some ⟨2020, 1, 2⟩, some ⟨2023, 6, 1⟩, .rolloverToNextWorkday⟩ =
        .determined .extinguished := by
  decide

/-- 见证（一年期末日与次日）：知悉日 `2024-03-10`，一年届满日 `2025-03-10`（全工作日合成日历）。
当日行使判 `.timely`，次日行使判 `.extinguished`。 -/
theorem creditor_revocation_exact_period_one_year_deadline_witness :
    evaluateCreditorRevocationExactPeriod revocationWitnessCalendar2025
      ⟨some ⟨2020, 12, 31⟩, some ⟨2024, 3, 10⟩, some ⟨2025, 3, 10⟩, .rolloverToNextWorkday⟩ =
        .determined .timely ∧
    evaluateCreditorRevocationExactPeriod revocationWitnessCalendar2025
      ⟨some ⟨2020, 12, 31⟩, some ⟨2024, 3, 10⟩, some ⟨2025, 3, 11⟩, .rolloverToNextWorkday⟩ =
        .determined .extinguished := by
  decide

/-- 见证（行为日缺失时缺历原因保留）：行为日缺失（`none`），知悉日 `2024-03-10`、行使日
`2025-03-11`；一年期届满日 `2025-03-10` 未获 2000–2024 日历覆盖，原样返回
`.unknown .missingHolidayData`（不抹成一般待核）；改用覆盖 2025 年的全工作日合成日历时，
一年期已届满，判 `.determined .extinguished`。 -/
theorem creditor_revocation_exact_period_missing_act_day_missing_holiday_data_witness :
    evaluateCreditorRevocationExactPeriod revocationWitnessCalendar
      ⟨none, some ⟨2024, 3, 10⟩, some ⟨2025, 3, 11⟩, .rolloverToNextWorkday⟩ =
        .unknown .missingHolidayData ∧
    evaluateCreditorRevocationExactPeriod revocationWitnessCalendar2025
      ⟨none, some ⟨2024, 3, 10⟩, some ⟨2025, 3, 11⟩, .rolloverToNextWorkday⟩ =
        .determined .extinguished := by
  decide

/-- 见证（行为日缺失时通知冲突原因保留）：行为日缺失（`none`），知悉日 `2024-03-10`、行使日
`2025-03-11`；两条合成通知在一年期届满日 `2025-03-10` 分类相反，合并为冲突，原样返回
`.unknown .scheduleConflict`（不抹成一般待核）。 -/
theorem creditor_revocation_exact_period_missing_act_day_schedule_conflict_witness :
    evaluateCreditorRevocationExactPeriod revocationConflictCalendar
      ⟨none, some ⟨2024, 3, 10⟩, some ⟨2025, 3, 11⟩, .rolloverToNextWorkday⟩ =
        .unknown .scheduleConflict := by
  decide

/-- 见证（五年期独立届满，另一路缺历或缺知悉日仍消灭）：合成全工作日日历截至 `2026-03-31`，
行为日 `2021-03-01`、行使日 `2026-03-02`，五年期届满日 `2026-03-01` 已过。
① 知悉日 `2025-09-15`，一年期届满日 `2026-09-15` 超出日历覆盖（缺历），仍判消灭；
② 知悉日缺失（`none`），一年期无法核验，五年期已过仍判消灭。 -/
theorem creditor_revocation_exact_period_five_year_expired_witness :
    evaluateCreditorRevocationExactPeriod revocationWitnessCalendar2026
      ⟨some ⟨2021, 3, 1⟩, some ⟨2025, 9, 15⟩, some ⟨2026, 3, 2⟩, .rolloverToNextWorkday⟩ =
        .determined .extinguished ∧
    evaluateCreditorRevocationExactPeriod revocationWitnessCalendar2026
      ⟨some ⟨2021, 3, 1⟩, none, some ⟨2026, 3, 2⟩, .rolloverToNextWorkday⟩ =
        .determined .extinguished := by
  decide

end CnLaw.Semantics.CreditorRevocationExactPeriod
