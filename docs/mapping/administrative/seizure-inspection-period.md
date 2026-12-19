## 《行政强制法》第 25 条第 3 款：检测期间整段排除后，查封扣押期间没有上界（`CnLaw/Semantics/Administrative/Enforcement/SeizurePeriod.lean`）

语料依据（`lexifina/china-law@8cfb75cf`，全国骨架 `cn_04_057`，2012-01-01 施行）：

- 第 25 条第 1 款：查封、扣押的期限不得超过三十日；情况复杂经批准可以延长，但延长期限不得超过三十日。
- 第 25 条第 3 款：对物品需要检测、检验、检疫或者技术鉴定的，**查封、扣押的期间不包括**该期间；该期间应当明确并书面告知，费用由行政机关承担。
- 第 27 条：应当及时查清事实，在**本法第二十五条规定的期限内**作出处理决定。
- 第 28 条第（四）项：查封、扣押期限已经届满的，应当及时解除。

本模块核验算术结构，不判断个案检测是否必要、期间是否真实，也不涉及第 26 条保管与第 28 条其余解除事由。

| 法定条款项 / 核验目的 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|
| 第 25 条第 1 款：未延长 30 日、经批准延长 60 日，两者都是上界 | `nominalPeriod`, `art25p1Model` | `nominal_bounded`, `nominal_values` |
| 第 25 条第 3 款：实际期间 = 名义期间 + 检测日数；检测日数无上限时实际期间无上限 | `actualPeriod`, `art25p3Model` | `actual_unbounded`, `inspection_witness` |
| 封顶本身未失效：无检测时实际期间不超过 60 日 | `actualPeriod` | `nominal_cap_holds_without_inspection` |
| 第 27 条的处理期限与第 25 条实际期间同步，同样无上界 | `decisionDeadline`, `art27Model` | `decision_deadline_unbounded` |
| 第 28 条第（四）项以期限届满为解除条件；检测未结束时即使名义 60 日已过也不触发 | `releaseDue`, `art28p4Model` | `no_release_before_expiry`, `release_on_expiry`, `release_deferred_by_inspection` |
| 检测期间是否有隐含上限：字面无上限与目的读入合理上限两项候选，均 `unverified` | `impliedCapCandidate`, `literalNoCapCandidate`, `inspectionCandidatesModel` | `inspection_readings_disagree`, `inspection_candidates_pending` |

**为什么这是结构问题而不是个案问题**：第 25 条第 1 款的 30 + 30 日是上界，第 25 条第 3 款却把这个上界的计算基数中的检测时段整段拿掉，
并且只要求「期间应当明确，并书面告知」，**没有给该期间任何上限**。算例：未延长、检测 120 日，实际占有 150 日。
同一「第二十五条规定的期限」又被第 27 条的处理期限与第 28 条第（四）项的解除条件援引，于是处理与解除都被同步推迟。

**建模边界**：`nominalPeriod` 只取第 1 款的两个上界，不判断延长批准是否实际作出；`actualPeriod` 只做加法，不推断「明确」是否隐含合理期限。
两项候选读法均不进入现行规则集；本模块不认定该现象属于 `legislativeDefect`、`interpretiveGap` 还是 `constructiveLeave`。

## 查重与覆盖说明

- `Enforcement/Suspension.lean`（第 39、40 条中止执行）、`SubstitutePerformance.lean`（第 50–52、69 条代履行）、`EmergencyCoercion.lean`（第 19、20 条紧急当场实施）均不涉及第 25 条的期间计算。
- 本仓库同一分支族的 `Enforcement/SeizureDelivery.lean` 处理第 18、24 条的当场交付，与期间计算不重叠。
- 统一缺陷账本中《行政强制法》只有三条线索（`7f8dabcd0186`、`924d7395c5c3` 为第 18、24 条交付；`2735073bec5c` 为第 65 条），均不涉及第 25 条。
- 全仓检索「检测、检验、检疫或者技术鉴定的期间」未发现其他模型，本专题为该款首次形式化。

## 复验

```sh
lake env lean CnLaw/Semantics/Administrative/Enforcement/SeizurePeriod.lean
python scripts/semantic_coverage.py --law-id cn_04_057
python scripts/verify_all.py --stage topic
python scripts/check_semantics_conformance.py --base <base>
```
