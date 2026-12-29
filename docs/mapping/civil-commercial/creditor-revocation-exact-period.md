## 《民法典》第 541 条债权人撤销权一年/五年双除斥期间精确公历入口（独立分支短路）

模块 `CnLaw.Semantics.CivilCommercial.Contracts.CreditorRevocationExactPeriod`，命名空间 `CnLaw.Semantics.CreditorRevocationExactPeriod`。

《中华人民共和国民法典》（`cn_03_001`，2020-05-28 通过，2021-01-01 施行）第 541 条规定，撤销权自债权人知道或者应当知道撤销事由之日起一年内行使；自债务人的行为发生之日起五年内没有行使撤销权的，撤销权消灭。第 199 条规定该等撤销权的存续期间不适用有关诉讼时效中止、中断和延长的规定。旧模块 `CnLaw.Semantics.CreditorRevocation` 以 365/1825 日平年整日近似两个期间，共享桥 `StatutoryTimePeriodBridge.evaluateCreditorRevocationExact` 已给出单日历精确入口（`#1868` 补齐 `knownDay = none` 失效关闭）。本模块不改动旧模块与共享桥的公开签名，新增以多年度法定节假日历 `StatutoryHolidayCalendar` 为输入的精确入口 `evaluateCreditorRevocationExactPeriod`，补齐「独立分支短路」：任一路期间已独立届满且行使日晚于其届满日的，不因另一路缺日历或缺失行为日而降级为未定。

| 依据 | 输入与计算 | 可核验的定理 |
| --- | --- | --- |
| 第 541 条第 1 句、第 199 条 | 行为日、知悉日、行使日均合法且时序一致；一年相对期间自 `knownDay` 起已独立届满（行使日晚于该届满日）时，无论五年绝对期间是否缺日历或结果如何，均判 `.determined .extinguished`。 | `creditor_revocation_exact_period_one_year_expired_independent_of_five_year` |
| 第 541 条第 1 句 | 行为日缺失（`actDay = none`）时，自 `knownDay` 起一年相对期间已独立届满的，仍判 `.determined .extinguished`，不因行为日缺失退回未定。 | `creditor_revocation_exact_period_one_year_expired_without_act_day` |
| 第 541 条第 1 句 | 行为日缺失（`actDay = none`）、知悉日与行使日合法且行使日不早于知悉日时，一年相对期间计算缺历（`.missingHolidayData`）或通知冲突（`.scheduleConflict`，`r` 为任意 `TimeUnknownReason`），公开入口原样传播 `.unknown r`，不抹成一般待核。 | `creditor_revocation_exact_period_missing_act_day_one_year_unknown_propagates` |
| 第 541 条 | 公开入口只有在行为日、知悉日、行使日三者均已提供、均合法且时序一致（行使日不早于行为日与知悉日、知悉日不早于行为日）时，才可能返回 `.determined .timely`；缺少任一日、非法日期或时序倒置均不得静默判及时。 | `creditor_revocation_exact_period_timely_requires_complete_facts` |
| 第 541 条第 2 句 | 五年绝对期间已确定且行使日未超出、但知悉日缺失（`knownDay = none`）时，保持 `.determined .undetermined`（不静默判 `.timely`）。 | `creditor_revocation_exact_period_missing_known_day_within_five_years_undetermined` |
| 第 541 条第 2 句 | 五年绝对期间计算缺日历数据（`.unknown r`）且知悉日缺失时，原样传播 `.unknown r`。 | `creditor_revocation_exact_period_missing_known_day_five_year_unknown` |
| 第 541 条第 2 句 | 行为日、知悉日、行使日均合法且时序一致；五年绝对期间已独立届满（行使日晚于该届满日）且一年相对期间计算返回未知（含缺历 `.missingHolidayData`、通知冲突 `.scheduleConflict` 等任意 `r`）时，五年期已独立届满仍判 `.determined .extinguished`。 | `creditor_revocation_exact_period_five_year_expired_independent_of_one_year` |
| 第 541 条第 2 句 | 行为日合法、知悉日缺失（`knownDay = none`）时，五年绝对期间已独立届满的，仍判 `.determined .extinguished`，不因一年期无法核验而退回未定。 | `creditor_revocation_exact_period_five_year_expired_without_known_day` |
| 第 541 条 | 行为日 `2020-01-01`、知悉日 `2020-01-02`、行使日 `2025-06-01`：五年届满日 `2025-01-01` 超出所给日历覆盖（缺日历），但一年期 `2021-01-02` 已独立届满，判 `.determined .extinguished`。 | `creditor_revocation_exact_period_one_year_short_circuit_witness` |
| 第 541 条 | 行为日缺失（`none`）、知悉日 `2020-01-02`、行使日 `2023-06-01`：一年期已届满，判 `.determined .extinguished`。 | `creditor_revocation_exact_period_missing_act_day_witness` |
| 第 541 条 | 行为日 `2020-12-31`、知悉日 `2024-03-10`（一年届满日 `2025-03-10`，五年届满日 `2025-12-31`）：当日行使判 `.timely`，次日判 `.extinguished`。 | `creditor_revocation_exact_period_one_year_deadline_witness` |
| 第 541 条 | 行为日缺失（`none`）、知悉日 `2024-03-10`、行使日 `2025-03-11`：一年期届满日 `2025-03-10` 缺历时原样返回 `.unknown .missingHolidayData`；改用覆盖 2025 年的全工作日合成日历时一年期已届满，判 `.determined .extinguished`。 | `creditor_revocation_exact_period_missing_act_day_missing_holiday_data_witness` |
| 第 541 条 | 行为日缺失（`none`）、知悉日 `2024-03-10`、行使日 `2025-03-11`：两条合成通知在届满日 `2025-03-10` 分类相反，合并为冲突，原样返回 `.unknown .scheduleConflict`。 | `creditor_revocation_exact_period_missing_act_day_schedule_conflict_witness` |
| 第 541 条 | 合成全工作日日历截至 `2026-03-31`，行为日 `2021-03-01`、行使日 `2026-03-02`（五年届满日 `2026-03-01` 已过）：知悉日 `2025-09-15`（一年期 `2026-09-15` 缺历）或知悉日缺失，均判 `.determined .extinguished`。 | `creditor_revocation_exact_period_five_year_expired_witness` |

旧模块 `CnLaw.Semantics.CreditorRevocation`（365/1825 日近似）与共享桥 `StatutoryTimePeriodBridge.evaluateCreditorRevocationExact`（单次 `DaySchedule`）保留原公开签名；需要多年度节假日历及独立分支短路时，应使用本模块的精确入口。本分片未新增或修改法条原文；本模块的见证日历为合成数据（非官方放假通知），仅用于边界核验。
