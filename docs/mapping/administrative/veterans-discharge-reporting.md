## 《兵役法》第 17、29 条与《退役军人安置条例》第 51 条：退役后报到期限的起算点错位（`CnLaw/Semantics/Administrative/Veterans/DischargeReporting.lean`）

语料依据（`lexifina/china-law@8cfb75cf`）：

- 《兵役法》（全国骨架 `cn_04_006`，2021-10-01 施行）第 17 条：退出现役的**士兵**自退出现役之日起四十日内，
  退出现役的**军官**自确定安置地之日起三十日内，到安置地兵役机关办理兵役登记信息变更。
- 同法第 29 条第 2 款：士兵**退出现役的时间为部队下达退出现役命令之日**。
- 《退役军人安置条例》（2024-09-01 施行）第 51 条第 2 款：自主就业的退役军士和义务兵应当自**被批准退出现役之日**起
  30 日内到安置地退役军人工作主管部门报到；**无正当理由**超过 30 日不报到的，**视为放弃安置待遇**。

本模块只做文本与算术核对，不判断个案中批准日与命令日的实际间隔，不判断「正当理由」是否成立，
也不判断该错位是否属于立法有意设计。

| 法定条款项 / 核验目的 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|
| 第 17、29 条：士兵兵役登记期限为下达命令之日起四十日 | `registrationDeadline`、`registrationModel` | — |
| 条例第 51 条：自主就业退役士兵自批准之日起三十日内报到 | `reportDeadline`、`reportModel` | — |
| 条例第 51 条：无正当理由逾期超过三十日视为放弃安置待遇，「超过」为严格超过，失权时点为批准日起六十一日 | `waiverDay` | — |
| 批准日与命令日同日时，失权时点晚于兵役登记期限 | `registrationDeadline`、`waiverDay` | `same_day_waiver_after_registration` |
| 命令日比批准日晚上 22 日以上时，安置待遇失权早于兵役登记期限届满 | `waiverDay`、`registrationDeadline` | `waiver_before_registration` |
| 边界：相隔 21 日两者同日届满，相隔 22 日失权先到 | `waiverDay`、`registrationDeadline` | `gap_boundary_witness` |
| 报到期限与兵役登记期限同日届满，当且仅当批准日比命令日晚十日 | `reportDeadline`、`registrationDeadline` | `report_and_registration_cross_iff` |
| 批准日早于命令日时，报到期限恒早于登记期限 | `reportDeadline`、`registrationDeadline` | `report_first_when_approved_first` |
| 算例：同日批准、同日下达命令时报到期限早于登记期限十日 | `reportDeadline`、`registrationDeadline` | `same_day_report_first` |
| 三十日宽限不被吞掉，失权时点恒晚于报到期限 | `waiverDay`、`reportDeadline` | `waiver_after_report` |
| 军官期限自「确定安置地之日」起三十日，该时点条文未定义 | `officerDeadline`、`officerModel` | — |
| 士兵期限早于军官期限，当且仅当命令日比确定安置地之日早十日以上 | `registrationDeadline`、`officerDeadline` | `officer_later_iff` |

**错位的来源**：第 17 条对士兵用「退出现役之日」，第 29 条把该日定义为「下达退出现役命令之日」；
条例第 51 条却用「被批准退出现役之日」。两个事件在文本上相互独立：批准在先、下达命令在后是常态。
按严格「超过三十日」口径，失权时点为批准日起六十一日；相隔 20 日以内时两项期限的先后仍符合直觉
（先报到、后登记），相隔 21 日时两者同日届满，相隔 22 日以上后当事人可能在兵役登记期限尚未届满时就已丧失安置待遇，
同一名退役士兵的两项义务在时间上倒挂。

**「无正当理由」的处理**：该要件是失权后果的独立前提，模型不推定其成立，`waiverDay` 只给出「无正当理由」成立时的失权时点，
是否存在正当理由由调用方作为外部事实核对。

**建模边界**：日期为同一时基的整数日序号，不换算日历、不使用工作日规则、不计算送达与途中时间。
军官一侧「确定安置地之日」由外部核定，本条未定义其确定时点，模型只核对该起算点与三十日长度的关系。

## 查重与覆盖说明

- `Reservists/Service.lean` 处理《预备役人员法》（`cn_04_078`）的降衔、征召与退出，与《兵役法》第 17、29 条及安置报到期限无重叠。
- `data/semantic_coverage` 此前未登记《兵役法》任何条文（该法 65 条、零覆盖）；本专题新增第 17、29 条。
- 开放 PR #1850 同样涉及《兵役法》，但其建模对象是第 20 条征集年龄窗口与军士退休条件（`MilitaryService/ConscriptionAndNcoResettlement.lean`），
  不涉及第 17、29 条的退役后登记与报到期限，与本专题不重叠。
- 开放 PR #2665 涉及《退役军人保障法》第 14 条与安置条例第 51 条「按照规定时间」报到，覆盖的是安置方式与报到核对，
  本专题核对的是起算点与失权时点的算术关系，两者互补而非重复。
- 统一缺陷账本中无《兵役法》退役登记与报到期限的既有线索。

## 复验

```sh
lake env lean CnLaw/Semantics/Administrative/Veterans/DischargeReporting.lean
python scripts/semantic_coverage.py --law-id cn_04_006
python scripts/verify_all.py --stage topic
python scripts/check_semantics_conformance.py --base <base>
```
