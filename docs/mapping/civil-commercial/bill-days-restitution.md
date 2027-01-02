## 对前手的追索期过了，能否据此向出票人要回未付的 60 元？

模块 `CnLaw.Semantics.CivilCommercial.Bills.BillLimitationPeriods`，命名空间 `CnLaw.Semantics.BillLimitationPeriods`。[日数入口](../../../CnLaw/Semantics/CivilCommercial/Bills/BillLimitationPeriods.lean)保留原有签名。这里核对同一票据、同一被请求人和相应的权利。实际期限另用[公历入口](bill-limitation-periods-exact.md)计算。

### 一笔汇票，两类期限

设一张定日付款汇票到期当日被拒付，记为第 0 日。票面 100 元，已付 40 元。假定没有因记载欠缺而失权，也没有时效中断。下表按旧程序的 180 日和 730 日近似值对照。

| 输入哪项权利 | 核对日 | 被请求人 | 第 18 条的计算结果 |
| --- | ---: | --- | --- |
| 对前手的追索权 | 181 | 出票人 | 缺少对出票人失权的依据，联动结果留空 |
| 对出票人的权利 | 181 | 出票人 | 票据权利仍在期内 |
| 对出票人的权利 | 730 | 出票人 | 近似期间的最后一天，仍在期内 |
| 对出票人的权利 | 731 | 出票人 | 已过近似期间，可核对出 6,000 分差额 |

第一行中，单独调用 `evalBillLimitation` 仍能查到前手的期间已过。联动入口 `evalBillLifecycle` 另外核对被请求人。它返回空值时，应改查对该人的权利、起算事实与适用期限。这个结果没有认定出票人的权利义务已经消灭。

### 付款人、承兑人和前手

- [票据法第 17、18 条](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5211816/content.html)按 2004 年 8 月 28 日修正施行的文本核对。第 17 条第 1 款第 1 项的两种起算方式均须核实出票人或承兑人的真实身份。第 2 项只查支票出票人。
- 同法第 40 条第 3 款规定见票即付的汇票无需提示承兑。单凭票据种类无法填入承兑人。第 73 条第 1 款的本票由出票人自己承诺付款，不能虚构另一承兑人。未核清实际角色时先核实票据。
- [票据纠纷司法解释第 17 条](https://cicc.court.gov.cn/html/1/380/385/12842.html)按 2020 年修正、2021 年 1 月 1 日施行的版本核对。第 17 条第 1 款第 3、4 项中的前手不包含出票人。对承兑人的期间也须回到第 1 项。该解释第 19 条要求另核中断事由及其所及当事人。
- `hasDefectiveParticulars` 填真，须已核实因记载欠缺对该被请求人失权。只发现票面瑕疵不足以填真。对其他前手提出第 18 条请求时，材料齐备会返回对象不符。缺日期或票面金额则保留空值。

本表限日数近似的回归核验。跨月、闰年及节假日须依第 107 条等另算。第 18 条民事请求权本身的诉讼时效另查。

### 证明索引

| 核对内容 | 定理 |
| --- | --- |
| 引文定位、五档期间与三类被请求人的关系 | `art18_target_sources`, `legacy_target_iff` |
| 选错期间、前手追索与再追索、日期及金额缺失 | `legacy_unrelated`, `legacy_prior_periods`, `legacy_absent` |
| 主体、两种失权依据、正数余额与返还金额的充要条件 | `legacy_claim_iff` |
| 181、730、731 日的效果，独立记载欠缺、付清和对象不符 | `legacy_respondent_example`, `legacy_independent_loss` |
| 档位、层级、缺失日期、起算和届满边界、三段划分 | `art17_five_categories_months_and_days`, `art17_limitation_hierarchy`, `art17_missing_start_returns_none`, `art17_missing_exercise_returns_none`, `art17_start_day_excluded`, `art17_next_day_timely`, `art17_expiry_day_timely`, `art17_after_expiry_extinguished`, `art17_period_partition` |
| 未付款、票面缺失、尚在期内、超期及记载欠缺、付清、其他前手 | `art18_payment_conservation`, `art18_missing_face_returns_none`, `art18_active_bill_right_no_restitution`, `art18_expired_right_triggers_restitution`, `art18_defective_record_triggers_restitution`, `art18_fully_paid_no_restitution`, `art18_non_drawer_acceptor_no_restitution` |
| 原有五档和金额实例 | `art17_five_categories_concrete`, `art18_restitution_concrete` |
