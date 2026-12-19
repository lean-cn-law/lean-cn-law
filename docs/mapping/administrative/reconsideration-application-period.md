## 《行政复议法》第 20、21 条：申请期限的三层结构与两个上限的交互（`CnLaw/Semantics/Administrative/Reconsideration/ApplicationPeriod.lean`）

语料依据（`lexifina/china-law@8cfb75cf`，全国骨架 `cn_04_036`，2023-09-01 修订，2024-01-01 施行）：

- 第 20 条第 1 款：自知道或者应当知道行政行为之日起**六十日**内提出申请；法律规定超过六十日的除外。
- 第 20 条第 3 款：行政机关未告知复议权利、复议机关和申请期限的，期限自知道或者应当知道这些事项之日起计算，但**自知道或者应当知道行为内容之日起最长不得超过一年**。
- 第 21 条：因不动产提出的申请自行政行为**作出之日**起超过二十年，其他申请自作出之日起超过五年，复议机关不予受理。

本模块只做文本与算术核对，不判断个案是否确知、告知是否实际作出、障碍是否成立，也不判断「法律规定超过六十日」的特别期限。

| 法定条款项 / 核验目的 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|
| 第 20 条第 1 款：一般期限自知道行为之日起六十日 | `ordinaryDeadline`、`art20p1Model` | — |
| 第 21 条：绝对上限自作出之日起，不动产二十年、其他五年 | `absoluteDeadline`、`art21Model` | — |
| 起算点不同：知道之日晚于作出之日时一般期限整体后移，绝对上限不动 | `ordinaryDeadline` | `starts_differ` |
| 第 20 条第 3 款：起算点后移至知道权利之日，但以知道内容之日起一年封顶 | `undisclosedDeadline`、`art20p3Model` | — |
| 知道权利之日距知道内容之日超过 305 日时封顶先到 | `undisclosedDeadline` | `cap_binds` |
| 不超过 305 日时六十日期限先到 | `undisclosedDeadline` | `sixty_binds` |
| 第 305 日两者同日届满、第 306 日封顶先到的边界算例 | `undisclosedDeadline` | `cap_boundary_witness` |
| 未告知时最后一日不晚于知道内容之日起一年 | `undisclosedDeadline` | `undisclosed_never_beyond_one_year` |
| 三层叠加取最早：一般期限、未告知封顶与绝对上限三者取小 | `lastDay`、`lastDayModel` | — |
| 已告知时一年封顶不适用，只剩六十日与绝对上限 | `lastDay` | `disclosed_ignores_cap` |
| 作出之日极早、知道之日极晚时第 21 条关闭申请 | `lastDay` | `absolute_can_bind` |
| 最后一日永不超过绝对上限；已告知时不超六十日；未告知时不超封顶 | `lastDay` | `last_day_le_absolute`、`disclosed_last_day_le_sixty`、`undisclosed_last_day_le_cap` |
| 三层全部适用算例：知道内容第 0 日、知道权利第 100 日、非不动产、未告知，最后一日为 160 | `lastDay` | `layered_witness` |

**两个上限的交互**：第 20 条第 3 款的一年自「知道行为内容之日」起算，第 21 条的五年或二十年自「作出之日」起算。
起算点不同意味着：一般期限随知道之日推后，一年封顶只随知道内容之日推后，绝对上限完全不随知情推后。
知道内容越晚，一年封顶越晚，但绝对上限仍在原处；知道内容晚于作出之日五年以上（非不动产）时，第 21 条先于一年封顶关闭申请。
第 21 条对这种情形是否仍一律适用，条文未写；本模块只证明两个上限的算术关系，不选择解释立场，也不定性为立法瑕疵、解释空白或有意留白。

**建模边界**：日期以同一时基的整数日序号表示，年按 365 日折算（已在声明处标注近似），不换算日历、不使用工作日规则，不计算障碍顺延与中断。
`starts_differ` 只证明起算点后移会推后一般期限，不证明具体个案的最后一日。

## 查重与覆盖说明

- `Reconsideration/ReconsiderationSummary.lean` 覆盖第 36、53–55、62、88、90 条的简易程序准入、审理人数与期限，不涉及第 20、21 条的申请期限。
- `Reconsideration/Correction.lean`、`Fine.lean`、`Hearing.lean`、`ReconsiderationAgreement.lean`、`ReconsiderationEnforcement.lean` 分别处理补正、罚款、听证、协议与执行，均未覆盖申请期限。
- `Findings/AdminRegsZ3Discoveries.lean` 的 `adminReg_reconsideration_15day_clashes_with_art20` 处理行政法规 15 日期限与第 20 条第 1 款六十日的位阶冲突，只用到「六十日」一个数，不涉及第 20 条第 3 款的一年封顶与第 21 条的绝对上限。
- 统一缺陷账本中《行政复议法》的线索不涉及第 20 条第 3 款与第 21 条的交互。
- `data/semantic_coverage` 此前只登记该法第 78 条一条；本专题新增第 20、21 条两条。

## 复验

```sh
lake env lean CnLaw/Semantics/Administrative/Reconsideration/ApplicationPeriod.lean
python scripts/semantic_coverage.py --law-id cn_04_036
python scripts/verify_all.py --stage topic
python scripts/check_semantics_conformance.py --base <base>
```
