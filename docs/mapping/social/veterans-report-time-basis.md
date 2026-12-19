## 《退役军人保障法》第 14 条与《退役军人安置条例》第 51 条：报到「规定时间」的三档基准（`CnLaw/Semantics/Social/Veterans/ReportTimeBasis.lean`）

语料依据（`lexifina/china-law@8cfb75cf`）：

- 《退役军人保障法》（全国骨架 `cn_06_026`，2021-01-01 施行）第 14 条：退役军人应当在**规定时间**内，持军队出具的退役证明到安置地人民政府退役军人工作主管部门报到。
- 《退役军人安置条例》（2024-09-01 施行）第 51 条第 1 款：以转业、逐月领取退役金、复员方式安置的退役军官，由主管部门**发出接收安置报到通知**，所在部队应当及时办理手续并**督促按时报到**。
- 同条第 2 款：以逐月领取退役金、安排工作、供养方式安置的军士和义务兵，应当**按照规定时间**报到；自主就业的军士和义务兵，自**被批准退出现役之日**起 30 日内报到。
- 同款后句：无正当理由不按照规定时间报到**超过 30 日**的，**视为放弃安置待遇**。

本模块只做文本核对，不判断主管部门实际如何确定通知日或规定时间，不判断「正当理由」是否成立，
也不判断外部文件对各类安置方式的具体日数。

| 法定条款项 / 核验目的 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|
| 条例第 51 条：自主就业一档自批准退出现役之日起三十日 | `reportDeadline`、`reportModel` | `self_employed_fixed` |
| 条例第 51 条：其余三档的期限完全由外部基准与日数决定 | `reportDeadline` | `other_tiers_fully_external` |
| 条例第 51 条：失权时点为报到期限届满后三十日 | `waiverDay`、`waiverModel` | — |
| 外部基准每晚一日，失权时点也晚一日 | `waiverDay` | `waiver_shifts_with_external_basis` |
| 三十日宽限恒晚于报到期限，不会被吞掉 | `waiverDay` | `waiver_after_deadline` |
| 同一条文内只有自主就业一档的失权时点可单独算出 | `waiverDay` | `computable_only_for_self_employed` |

**结构**：条例第 51 条在同一款里给出三档基准。自主就业一档自带「批准退出现役之日起 30 日」，可独立算出；
以转业、逐月领取退役金、复员方式安置的军官以「接收安置报到通知」为基准，其余两档以「规定时间」为基准，
条例本身都不给日数。而「视为放弃安置待遇」这一后果挂在报到期限届满后三十日，
`waiver_shifts_with_external_basis` 表明失权时点随外部基准逐日平移，`computable_only_for_self_employed` 表明
同一条文内只有一档的失权时点能仅凭条例算出。上位法第 14 条同样只写「规定时间」。

**建模边界**：日期为同一时基的整数日序号，不换算日历、不使用工作日规则、不计送达与途中时间。
外部基准与外部日数以输入形式出现，本模块不猜测其内容，也不评价外部文件是否已有明确规定。

## 查重与覆盖说明

- `Social/VeteransProtection/Support.lean` 已覆盖第 14 条的报到核对（`report_iff`、`report_edges`、`report_last`、`report_unresolved`），
  但它把可报到区间作为外部输入，并明确「无统一天数假设，不判逾期后果」。本专题补的正是该模块留下的那一半：
  三档基准分别来自何处，以及三十日宽限挂在外围基准之后时失权时点能否仅凭条文算出。
- `Administrative/Veterans/DischargeReporting.lean` 处理《兵役法》第 17、29 条与条例第 51 条自主就业一档的起算点错位（批准日与命令日），
  只涉及自主就业一档，不涉及其余三档的基准来源。
- `data/semantic_coverage` 此前登记《退役军人保障法》12 条，其中第 14 条由 `Support.lean` 登记；本专题为该条新增一组关于基准来源的定理，不重复其报到区间核对。
- 统一缺陷账本中该法无任何线索；开放 PR 中无退役军人保障法专题。

## 复验

```sh
lake env lean CnLaw/Semantics/Social/Veterans/ReportTimeBasis.lean
python scripts/semantic_coverage.py --law-id cn_06_026
python scripts/verify_all.py --stage topic
python scripts/check_semantics_conformance.py --base <base>
```
