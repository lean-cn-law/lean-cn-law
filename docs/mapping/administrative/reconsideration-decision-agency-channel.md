## 《行政复议法》第 30、32 条：经原机关提交时审查期无法起算（`CnLaw/Semantics/Administrative/Reconsideration/DecisionAgencyChannel.lean`）

语料依据（`lexifina/china-law@8cfb75cf`，《行政复议法》，全国骨架 `cn_04_036`，2024-01-01 施行）：

- 第 30 条第 1 款：复议机关收到申请后应当在**五日**内审查；第 3 款：审查期限届满未作出不予受理决定的，**届满之日起视为受理**。
- 第 32 条：对当场作出或者依据电子技术监控设备记录的违法事实作出的处罚决定不服的，**可以**通过作出决定的行政机关提交申请；
  该机关收到后应当**及时处理**；**认为需要维持**处罚决定的，应当自收到之日起**五日**内转送复议机关。

本模块只做文本核对，不判断原机关实际如何「及时处理」，不判断个案是否属于当场作出或者电子技术监控设备记录的情形，
也不判断当事人是否选择该渠道（条文用「可以」）。

| 法定条款项 / 核验目的 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|
| 第 32 条：认为需要维持时五日转送期限 | `transferDue`、`handlingWithinText`、`art32Model` | `uphold_day_six_is_late` |
| 第 32 条：不认为需要维持时只有「及时处理」，任何日数都满足条文 | `handlingWithinText` | `non_uphold_no_day_is_late` |
| 第 30 条：审查期自复议机关收到申请之日起五日 | `reviewDeadline`、`reviewDeadlineModel` | — |
| 直接提交时审查期在提交日确定起算 | `reviewArrival` | `direct_clock_starts` |
| 经原机关提交且认为需要维持时，审查期自转送日起算 | `reviewArrival` | `uphold_clock_starts_at_transfer` |
| 经原机关提交且不认为需要维持时，条文未规定申请何时到达，审查期没有起算点 | `reviewArrival` | `non_uphold_clock_never_starts` |
| 两条渠道结构性不同，不是一个期限长短的差别 | `reviewDeadline` | `channels_differ` |
| 认为需要维持时，审查期届满日至多为提交日后十日 | `reviewDeadline` | `uphold_deadline_at_most_ten` |

**两处结构**：其一，五日的转送期限只挂在「认为需要维持」一个分支上，不认为需要维持时条文只写「及时处理」，没有日数，
`non_uphold_no_day_is_late` 证明该分支下不存在可违反的期限。
其二，第 30 条的五日审查期自复议机关「收到申请」起算，而经原机关提交时到达日取决于原机关；
在不认为需要维持的分支上，条文既未要求转送，也未规定其他去向，`non_uphold_clock_never_starts` 证明审查期没有起算点，
第 30 条第 3 款的视为受理因此也不会触发。

**建模边界**：日期为同一时基的整数日序号，不换算日历、不使用工作日规则、不计送达与途中时间。
`handlingWithinText` 只核对条文写出的期限挂在哪一分支，不评价「及时处理」在执法实践中如何认定。

## 查重与覆盖说明

- `Reconsideration/Correction.lean` 覆盖第 30、31、88 条与实施条例第 28 条的补正流程，其 `deemedAt` 只从已确定的审查期末日起算，不涉及第 32 条经原机关提交时到达日不确定的情形。
- `Reconsideration/ApplicationPeriod.lean` 覆盖第 20、21 条的申请期限，不涉及受理审查期。
- 统一缺陷账本中《行政复议法》的线索为第 19/30、39/41、65/67/72、2 条，均不涉及第 32 条的转送分支。
- `data/semantic_coverage` 此前登记该法第 78、20、21 条；本专题新增第 30、32 条。

## 复验

```sh
lake env lean CnLaw/Semantics/Administrative/Reconsideration/DecisionAgencyChannel.lean
python scripts/semantic_coverage.py --law-id cn_04_036
python scripts/verify_all.py --stage topic
python scripts/check_semantics_conformance.py --base <base>
```
