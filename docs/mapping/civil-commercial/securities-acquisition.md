## 《证券法》上市公司收购：5% 与 1% 权益变动披露、30% 要约义务与按比例收购（`CnLaw/Semantics/CivilCommercial/Securities/SecuritiesAcquisition.lean`）

模块 `CnLaw.Semantics.SecuritiesAcquisition`，命名空间 `CnLaw.Semantics.SecuritiesAcquisition`。

依据 `corpus/securities_law.md` 第 62 至 77 条（2019-12-28 第二次修订，2020-03-01 施行）。收购方式、5% 与 1% 权益变动披露、要约收购触发与期限、要约变更禁止、协议收购、30% 要约义务、收购后锁定与报告由外部布尔、整数或事实输入，本模块只判条件组合、日期边界与比例分配算术。第 66、72、77 条等载明事项与程序性规定未另设判断谓词。

第 63 条第 3 款与第 65 条第 2 款的适用范围分别登记，互不替代。第 63 条第 3 款适用于持股达到 5% 后每增加或者减少 1% 的情形，义务是在该事实发生的次日通知该上市公司并予公告；`notifiedNextDay` 按文义要求 `noticeDay = factDay + 1`（次日相等），事实发生当日或者更早的通知不合格（事实日 10、通知日 9 为假），晚于次日也不合格（第 12 日为假）；该款写“次日”，与同条前两款“三日内”、第 76 条“十五日内”的期限上限表述不同，故不采用将“次日”解释为期限上限的宽读法。第 65 条适用于要约收购触发与部分要约的按比例收购：仅在承诺出售的股份总额超过预定收购数量时按比例分配。

`proRataAllocation planned tendered totalTendered` 取 `planned * tendered / totalTendered` 的整数向下取整。超额承诺分支（0 < planned < totalTendered 且 tendered ≤ totalTendered）中，若 `totalTendered ∣ planned * tendered`，证明 `分配额 * 总量 = 预定量 * 承诺量`（`proRata_oversubscribed_exact`），例如预定 60、承诺总量 120、甲承诺 40 得 20，且 `20 * 120 = 60 * 40`（`proRata_60_40_120`）。非整除时按整数向下取整：`分配额 * 总量 < 预定量 * 承诺量 < (分配额 + 1) * 总量`（`proRata_floor_bounds`、`proRata_non_divisible_boundary`），带余除法恒等式 `分配额 * 总量 + 预定量 * 承诺量 % 总量 = 预定量 * 承诺量` 见 `proRata_division_algorithm`；余数（尾股）如何分配法条未规定，本模型不作裁断（例：预定 60、承诺总量 130、甲承诺 40，得 18，余 60 股；`18 * 130 = 2340 < 2400 < 2470 = 19 * 130`，`proRata_non_divisible_example`）。非超额分支维持原有全额受偿判定（`proRata_ge_tendered_when_not_oversubscribed`）。

| 条款与边界 | 可执行定义 | 全称定理 |
|---|---|---|
| 第 62 条：要约收购、协议收购及其他合法方式 | `AcquisitionMethod`, `acquisitionMethodLawful` | `acquisitionMethodLawful_total`, `acquisitionMethods_length` |
| 第 63 条第 1 款：持股达到 5% 的报告、通知、公告义务；三日内；期限内不得买卖 | `atLeastPercent`, `atLeastFivePercent`, `fivePercentReported`, `withinThreeDays`, `tradingBanDuringReport` | `atLeastPercent_iff`, `atLeastFivePercent_iff`, `five_percent_exact`, `fivePercentReported_iff`, `withinThreeDays_iff`, `three_day_boundary`, `tradingBanDuringReport_iff` |
| 第 63 条第 2 款：达到 5% 后每增减 5% 应报告公告；持股变动幅度 | `holdingChange`, `fivePercentStepReached` | `holdingChange_increase`, `holdingChange_decrease`, `fivePercentStepReached_iff` |
| 第 63 条第 3 款：达到 5% 后每增减 1%，应当在事实发生的次日通知并公告；次日相等，事前、当日与逾期通知均不合格 | `onePercentStepReached`, `notifiedNextDay` | `onePercentStepReached_iff`, `notifiedNextDay_iff`, `notified_before_fact_false`, `notified_after_next_day_false`, `next_day_boundary`, `next_day_notice_10` |
| 第 63 条第 4 款：违反前两款买入的超过规定比例部分股份，买入后三十六个月内不得行使表决权 | `votingRightsSuspended`, `excessOverAllowed` | `votingRightsSuspended_iff`, `voting_suspension_36_months_in`, `excessOverAllowed_positive_iff` |
| 第 64 条：公告应载明四项内容 | `art64ItemNames`, `announcementComplete` | `art64ItemCount`, `announcementComplete_iff` |
| 第 65 条第 1 款：达到 30% 后继续收购应发出全部或部分股份要约 | `atLeastThirtyPercent`, `mandatoryOfferRequired` | `atLeastThirtyPercent_iff`, `thirty_percent_exact`, `thirty_percent_below`, `mandatoryOfferRequired_iff` |
| 第 65 条第 2 款：部分要约承诺出售超过预定数量时按比例收购；整除时分配额乘总量等于预定量乘承诺量；非整除向下取整并声明尾股边界 | `proRataAllocation` | `proRata_le_planned`, `proRata_ge_tendered_when_not_oversubscribed`, `proRata_zero_total`, `proRata_floor_bounds`, `proRata_division_algorithm`, `proRata_oversubscribed_exact`, `proRata_non_divisible_boundary`, `proRata_60_40_120`, `proRata_non_divisible_example` |
| 第 67 条：收购要约期限不得少于三十日、不得超过六十日 | `offerPeriodValid` | `offerPeriodValid_iff`, `offer_period_boundaries` |
| 第 68 条：承诺期限内不得撤销要约；变更要约不得降低价格、减少预定股份、缩短期限或存在证监会规定的其他情形 | `OfferChange`, `offerChangeForbidden`, `forbiddenOfferChanges`, `revocationAllowed` | `offerChangeForbidden_total`, `forbiddenOfferChanges_length`, `offerChangeListBarred`, `revocationAllowed_iff` |
| 第 69 条：要约条件适用于全体股东；不同种类股份可提出不同收购条件 | `offerConditionsEqual` | `offerConditionsEqual_iff` |
| 第 70 条：要约期限内不得卖出被收购公司股票，不得以要约外形式或条件买入 | `offerPeriodTradingLawful` | `offerPeriodTradingLawful_iff` |
| 第 71 条：协议收购达成后三日内报告公告；公告前不得履行收购协议 | `agreementReportRequired`, `agreementPerformable` | `agreementReportRequired_iff`, `agreementPerformable_iff` |
| 第 73 条：协议收购达到 30% 后继续收购应发出要约；证监会规定免除的除外 | `agreementOfferRequired` | `agreementOfferRequired_iff` |
| 第 74 条：收购期限届满股权分布不符合上市要求的，其余股东有权按同等条件向收购人出售 | `remainingShareholdersPutRight` | `remainingShareholdersPutRight_iff` |
| 第 75 条：收购完成后十八个月内不得转让所持被收购公司股票 | `acquisitionLockupValid` | `acquisitionLockupValid_iff`, `acquisition_lockup_boundaries` |
| 第 76 条第二款：收购完成后十五日内报告并公告 | `completionReportTimely` | `completionReportTimely_iff`, `completion_report_15_day_boundary` |
