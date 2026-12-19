## 《行政诉讼法》第 81、83、88 条：三种审限的起算点、长度与延长条款（`CnLaw/Semantics/Procedural/AdministrativeLitigation/TrialDeadlines.lean`）

语料依据（`lexifina/china-law@8cfb75cf`，《行政诉讼法》，全国骨架 `cn_09_002`，2017-07-01 施行）：

- 第 81 条：第一审判决应当在**立案之日**起**六个月**内作出；有特殊情况需要延长的，由**高级人民法院批准**；高级人民法院一审需延长的，由**最高人民法院批准**。
- 第 83 条：简易程序由审判员一人独任审理，应当在**立案之日**起**四十五日**内审结。
- 第 88 条：上诉案件应当在**收到上诉状之日**起**三个月**内作出终审判决；延长批准机关与第 81 条相同。

本模块只做文本与算术核对，不判断个案是否「有特殊情况」、批准是否实际作出，也不判断扣除与不计入审限的事项。

| 法定条款项 / 核验目的 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|
| 第 81、83、88 条：三种审限与各自起算点 | `startDay`、`statutoryDays`、`deadline`、`deadlineModel` | — |
| 三种审限长度严格递减：简易 45 < 二审 90 < 一审 180 | `statutoryDays` | `lengths_ordered` |
| 一审与二审同日届满，当且仅当收到上诉状之日为立案日后 90 日 | `deadline` | `first_and_appeal_coincide_iff` |
| 二审起算点后移时一审审限完全不动 | `deadline` | `appeal_start_does_not_move_first` |
| 第 81、88 条有延长条款，第 83 条没有 | `extendable`、`extensionModel` | `summary_not_extendable`、`others_extendable` |
| 可延长的程序累计审限可超过任意上界 | `extendedDeadline` | `extensions_unbounded` |
| 简易程序的四十五日没有延长期 | `extendedDeadline` | `summary_has_no_extension` |
| 延长不改变起算点，只把届满日整体后移 | `deadline` | `extension_keeps_start` |

**三处结构**：其一，三种审限的起算点不同——一审与简易自立案之日，二审自收到上诉状之日，`appeal_start_does_not_move_first` 证明二审起算点后移时一审审限完全不受影响。
其二，一审与二审的延长都只有「有特殊情况」一个条件，条文未给次数或总时长上限，`extensions_unbounded` 证明累计审限可超过任意给定上界。
其三，简易程序的四十五日**没有**延长条款，与同法第 81、88 条形成对照，`summary_has_no_extension` 证明该档不存在延长期。

**建模边界**：日期为同一时基的整数日序号；月按 30 日折算（一审 180 日、二审 90 日），已在声明处标注为近似，日历末日由 `CnLaw.Kernel.TimePeriod` 另行处理。
不判断「特殊情况」是否成立，不判断批准机关是否实际批准，也不涵盖第 101 条指向民事诉讼法的扣除事项。

## 查重与覆盖说明

- `AdministrativeLitigation/SummaryTrack.lean` 覆盖第 82、83、84 条的简易程序准入与转换，其中第 83 条只核「一名审判员 + 四十五日」，不涉及与第 81、88 条审限的并列比较和延长条款的有无。
- `AdministrativeLitigation/FilingReview.lean` 覆盖第 44、45、49–52 条的起诉与立案，不涉及审限。
- 统一缺陷账本中《行政诉讼法》无线索；开放 PR 中无审限专题。
- `data/semantic_coverage` 此前登记该法 10 条（第 44、45、49、50、51、52、82、83、84、86 条）；本专题新增第 81、88 条，并为第 83 条补充审限比较与延长条款的定理。

## 复验

```sh
lake env lean CnLaw/Semantics/Procedural/AdministrativeLitigation/TrialDeadlines.lean
python scripts/semantic_coverage.py --law-id cn_09_002
python scripts/verify_all.py --stage topic
python scripts/check_semantics_conformance.py --base <base>
```
