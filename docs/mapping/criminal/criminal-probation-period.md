## 《刑法》第七十三条：缓刑考验期限

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第七十三条：拘役的缓刑考验期限为原判刑期以上一年以下，但是不能少于二个月。有期徒刑的缓刑考验期限为原判刑期以上五年以下，但是不能少于一年。缓刑考验期限，从判决确定之日起计算。第九十九条“以上、以下、以内，包括本数”为区间闭合的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ProbationPeriodCrime` · 命名空间 `CnLaw.Semantics.CriminalProbationPeriod`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第73条第一款（拘役缓刑考验期） | 原判拘役刑期 ≤ 缓刑考验期 ≤ 12 个月，且缓刑考验期 ≥ 2 个月（即 [max(原判刑期, 2), 12]）。 | `art73_detention_probation_bounds_iff`, `art73_detention_probation_bounds_negated_iff`, `art73_detention_probation_bounds_edges` |
| 第73条第二款（有期徒刑缓刑考验期） | 原判有期徒刑刑期 ≤ 缓刑考验期 ≤ 60 个月，且缓刑考验期 ≥ 12 个月（即 [max(原判刑期, 12), 60]）。 | `art73_fixed_term_probation_bounds_iff`, `art73_fixed_term_probation_bounds_negated_iff`, `art73_fixed_term_probation_bounds_edges` |

**未纳入本模块。** “原判刑期”与考验期的宣告、第三款起算日、第72条缓刑适用条件、缓刑撤销、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第73条第一款拘役缓刑考验期为闭区间 [max(原判刑期, 2), 12] 个月；第二款有期徒刑缓刑考验期为闭区间 [max(原判刑期, 12), 60] 个月（第99条“以上、以下”包括本数）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ProbationPeriodCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ProbationPeriodCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第073条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-probation-period.json`](../../../data/semantic_coverage/criminal-probation-period.json)。
