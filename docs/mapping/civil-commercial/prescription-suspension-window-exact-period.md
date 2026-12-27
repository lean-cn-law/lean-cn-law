## 《民法典》第 194 条诉讼时效中止「最后六个月窗口 + 满六个月宽限」精确公历入口

模块 `CnLaw.Semantics.CivilCommercial.GeneralProvisions.PrescriptionSuspensionWindowExactPeriod`，命名空间 `CnLaw.Semantics.PrescriptionSuspensionWindowExactPeriod`。

《中华人民共和国民法典》（`cn_03_001`，2020-05-28 通过，2021-01-01 施行）第 194 条规定，在诉讼时效期间的最后六个月内因法定障碍不能行使请求权的，诉讼时效中止；自中止时效的原因消除之日起满六个月，诉讼时效期间届满。旧模块 `CnLaw.Semantics.PrescriptionSuspensionWindow` 以 `sixMonthsDays = 180` 的固定日数近似上述两个六个月。本模块不改动旧模块公开签名，新增以多年度法定节假日历 `CnLaw.TimePeriod.StatutoryHolidayCalendar` 为输入的精确公历入口 `evaluateArt194ExactPeriod`：以 `suspensionTailStart?` 锚定最后六个自然月窗口（原始届满日不作节假日顺延），按公历六个月加第 203 条末日法定休假日顺延计算消除日后的宽限届满日；缺日历数据或通知冲突时失效关闭。

| 依据 | 输入与计算 | 可核验的定理 |
| --- | --- | --- |
| 第 194 条第 1–2 款 | 障碍不早于期间起算日时，本模块入口与 `StatutoryTimePeriodBridge.evaluateArt194Exact` 在 `cal.classify` 下逐点一致。 | `art194_exact_period_agrees_with_bridge` |
| 第 194 条第 1 款 | 原因在最后六个自然月第一日之前已消除（`c < tailStart`）的，中止不成立，届满日仍为原有效届满日。 | `art194_exact_period_cleared_before_window_normal` |
| 第 194 条第 2 款 | 中止不缩短期间：凡返回 `.extended eff` 的，结果届满日不早于原有效届满日。 | `art194_exact_period_extended_not_before_original` |
| 第 194 条第 1 款 | 障碍早于期间起算日（`2021-01-01 < 2021-03-12`）发生但延续进入最后六个月（消除日 `2023-10-01`）的，中止成立并延长至 `2024-04-01`。 | `art194_exact_period_preperiod_obstacle_still_suspends` |
| 第 194 条第 2 款 | 障碍持续超过原届满日（`2024-03-11`）至 `2025-01-15` 才消除的，届满日延至 `2025-07-15`。 | `art194_exact_period_obstacle_persists_past_expiry` |
| 第 194 条第 1 款、第 202 条 | 月末无对应日的倒推/后推不对称：`2023-08-31` 倒推六个月钳制为 `2023-02-28`，再加六个月为 `2023-08-28`（早 3 日）；窗口自次日 `2023-03-01` 起。闰年 `2024-08-31` / `2024-02-29` 同理。 | `art194_six_month_backward_forward_asymmetry` |
| 第 194 条第 2 款、第 203 条 | 原届满日 `2024-09-30`、原因 `2024-04-01` 消除，满六个月末日 `2024-10-01` 落入 10 月 1–7 日休假日块（合成日历），顺延至 `2024-10-08`。 | `art194_exact_period_grace_holiday_rollover_witness` |
| 第 194 条第 2 款 | 满六个月末日 `2025-01-02` 不在所给 2024 年日历覆盖范围内时返回 `.unknown .missingHolidayData`，不静默回落到 180 日近似。 | `art194_exact_period_missing_holiday_data_fails_closed` |

旧模块 `CnLaw.Semantics.PrescriptionSuspensionWindow` 保留 180 日近似与原公开签名；需要精确公历窗口、宽限及节假日顺延时，应使用本模块的精确入口（或 `StatutoryTimePeriodBridge.evaluateArt194Exact`）。本分片未新增或修改法条原文。本模块的见证日历均为合成数据，仅用于边界核验，非官方放假通知。
