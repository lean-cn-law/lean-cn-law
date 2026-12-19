## 《税收征收管理法》第 51、52 条：多缴退税与少缴追征的金钱后果不对称（`CnLaw/Semantics/Economic/Taxation/RefundRecoveryAsymmetry.lean`）

语料依据（`lexifina/china-law@8cfb75cf`，全国骨架 `cn_05_012`，2015-04-24 修正）：

- 第 51 条：税务机关发现多缴的「应当立即退还」；纳税人自结算缴纳税款之日起三年内发现的，可以要求退还**并加算银行同期存款利息**。
- 第 52 条第 1 款：税务机关责任致使少缴的，三年内可以要求补缴，**但是不得加收滞纳金**。
- 第 52 条第 2 款：纳税人计算错误等失误的，三年内可以追征税款、**滞纳金**；特殊情况延长到五年。
- 第 32 条：滞纳金按日加收滞纳税款**万分之五**。
- 《税收征收管理法实施细则》第 83 条：第 52 条的追征期自**应缴未缴或者少缴税款之日**起算。
- 《税收征收管理法实施细则》第 78 条第 3 款：退税利息按办理退税当天**活期存款利率**计算。

本模块只做文本与算术核对，不判断制度设计是否合理，也不判断个案属于哪一类失误。

| 法定条款项 / 核验目的 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|
| 第 51 条：只有纳税人发现多缴才加算银行同期存款利息 | `Discoverer`, `refundInterestDue`, `art51Model` | `interest_iff_taxpayer` |
| 第 52 条：税务机关责任不加收滞纳金，纳税人失误与偷税等加收 | `Fault`, `surchargeDue`, `art52Model` | `no_surcharge_iff_agency` |
| 核心不对称：税务机关自己发现时，多缴只退本金，少缴（纳税人失误）却要加收滞纳金 | `refundInterestDue`, `surchargeDue` | `agency_discovers_both_directions`, `no_mirror_treatment` |
| 第 32 条与实施细则第 78 条第 3 款：同一本金与天数，日利率低于万分之五时退税利息严格小于追征滞纳金 | `surchargeScaled`, `interestScaled` | `interest_below_surcharge`, `rate_equal_at_five` |
| 算例：本金 100 万元、365 日、活期日利率 0.1/10000，滞纳金 1,825,000 元、利息 3,650 元 | `surchargeScaled`, `interestScaled` | `rate_witness` |
| 起算点：退税请求期自发现日起算，追征期自应缴日起算；发现越晚，退税窗口整体后移而追征窗口不动 | `refundDeadline`, `recoveryDeadline`, `rules83Model` | `windows_offset`, `window_witness` |
| 税务机关发现多缴是否也应付利息：两项候选均 `unverified` | `agencyInterestCandidate`, `literalInterestCandidate` | `interest_readings_disagree`, `interest_candidates_pending` |

**三处不对称**：发现主体决定退税是否加算利息，少缴方向却按成因决定是否加收滞纳金；退税按活期存款利率，追征按日万分之五；
退税请求期自发现日起算，追征期自应缴日起算。三者叠加后，同一笔税款在两个方向上的金钱后果相差数个数量级。

**建模边界**：金额以整数分计，利率以「万分之一/日」为整数单位，不使用浮点；活期存款利率的具体取值由外部核定，本模型不硬编码。
`refundDeadline` 与 `recoveryDeadline` 只记录起算点与三年长度的对齐方式，不判断实际日历末日、中断与延长。
本模块不认定该现象属于 `legislativeDefect`、`interpretiveGap` 还是 `constructiveLeave`。

## 查重与覆盖说明

- `Taxation/PeerTaxAdministration.lean` 覆盖第 32 条滞纳金的按日算术与 2,000 日临界点，以及第 88 条双轨救济；本专题补的是第 51、52 条的对照，不重复其滞纳金乘式证明（本模块的 `surchargeScaled` 只作为对照项）。
- `Taxation/TaxRecovery.lean` 覆盖第 52 条第 2 款的追征期与实施细则第 81、82 条的金额门槛，不涉及第 51 条退税与两方向的利率对照。
- `Taxation/ComprehensiveIncomeReconciliation.lean` 处理个税汇算的多缴退还，属另一法源（个人所得税法），不涉及征管法第 51 条的利息规则。
- 统一缺陷账本中《税收征收管理法》的线索均为失效引用或机构旧称（第 28、50、82、90、5、15、16、22、31、53、60 条），无第 51、52 条。
- `data/semantic_coverage` 此前只登记该法第 88 条一条；本专题新增第 51、52、32 条三条。

## 复验

```sh
lake env lean CnLaw/Semantics/Economic/Taxation/RefundRecoveryAsymmetry.lean
python scripts/semantic_coverage.py --law-id cn_05_012
python scripts/verify_all.py --stage topic
python scripts/check_semantics_conformance.py --base <base>
```
