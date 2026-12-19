## 《军事设施保护法》第 36 条第 2 款：再次征求意见的轮次没有总期限（`CnLaw/Semantics/Administrative/MilitaryFacilities/ConsultationTimeline.lean`）

语料依据（`lexifina/china-law@8cfb75cf`，《军事设施保护法》，全国骨架 `cn_04_016`，2021-08-01 施行）第 36 条：

- 第 1 款：编制规划、安排可能影响军事设施保护的建设项目，应当书面征求有关军事机关意见。
- 第 2 款：审批部门应当审查征求意见情况；未征求意见的应当要求补充；
  **建设项目内容在审批过程中发生的改变可能影响军事设施保护的，应当再次征求**。
- 第 3 款：军事机关应当自收到征求意见函之日起三十日内书面答复；需要请示上级机关或者勘察、测量、测试的，
  答复时间可以适当延长，但通常不得超过九十日。

| 法定条款项 / 核验目的 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|
| 第 3 款：每轮答复不少于三十日 | `minRoundDays`、`minRoundModel` | — |
| 第 2 款：初始征求一轮；未征求时补充一轮；每次内容改变再触发一轮，改变次数不设上限 | `ReconsultTrace`、`rounds`、`roundsModel` | — |
| 补充征求与初始征求在轮次上等价 | `rounds` | `supplement_equals_initial` |
| 轮次随内容改变次数严格递增 | `rounds` | `rounds_strict_mono` |
| 每轮天数固定且为正时，轮次增加使合计时间严格增加 | `totalDays` | `totalDays_strict_mono` |
| 每轮不少于三十日时合计时间不少于轮次乘三十日 | `totalDays`、`minRoundDays` | `total_ge_thirty_per_round` |
| 对任意合计上限都存在超过它的轮次：条文没有总期限 | `totalDays`、`rounds` | `no_total_cap` |
| 三轮各三十日合计九十日，恰达单轮「通常」上限；四轮即超过 | `totalDays` | `three_rounds_reach_single_cap` |

**本条的结构**：第 2 款把「再次征求」绑定到内容改变这一事实，却没有限制改变次数，也没有为整个审批设定总期限；
第 3 款只约束单轮答复，三十日基准、九十日「通常」上限及超 90 日的外部例外认定都按轮适用。
两者叠加的结果是：单轮有期限，多轮合计没有总期限。三轮各三十日合计九十日，恰好等于单轮「通常」上限，
四轮就已超过。这是条文自身的时间结构，本专题只核对它，不评价反复变更在个案中是否合理，
也不把国防安全复核的制度弹性定性为缺陷。

**建模边界**：每轮按不少于三十日计，不计延长与例外；日期为同一时基的整数日序号，不换算日历。

## 查重与覆盖说明

- 开放 PR #2019（`MilitaryFacilities/ProtectionAndApprovals.lean`）已覆盖第 36 条第 2、3 款：
  30 日基准、90 日「通常」上限、超 90 日的外部例外认定（`art36ReplyDeadlineDays`、`art36ReplyTimely`）
  与审批门控（`art36ApprovalGateStatus`），含 30/31、90/91 日临界。
  本专题不重复这些内容，只补它未覆盖的「多轮合计无总期限」。
- 统一缺陷账本中无《军事设施保护法》第 36 条的多轮期限线索。
- `data/semantic_coverage` 本专题新增第 36 条；与 #2019 合并后该条覆盖完整。

## 复验

```sh
lake env lean CnLaw/Semantics/Administrative/MilitaryFacilities/ConsultationTimeline.lean
python scripts/semantic_coverage.py --law-id cn_04_016
python scripts/verify_all.py --stage topic
python scripts/check_semantics_conformance.py --base <base>
```
