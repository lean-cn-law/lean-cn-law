## 《刑法》第七十四条：累犯和犯罪集团的首要分子不适用缓刑

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第七十四条：对于累犯和犯罪集团的首要分子，不适用缓刑。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ProbationExclusionCrime` · 命名空间 `CnLaw.Semantics.CriminalProbationExclusion`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第74条（缓刑排除） | 累犯 ∨ 犯罪集团的首要分子 → 不适用缓刑。 | `art74_probation_exclusion_iff`, `art74_probation_exclusion_negated_iff`, `art74_probation_exclusion_edges` |

**未纳入本模块。** “累犯”“犯罪集团”“首要分子”的认定，第72条缓刑适用条件、第73条考验期限、第65条与第66条累犯规定、第26条犯罪集团规定，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第74条缓刑排除要件为“累犯 ∨ 犯罪集团的首要分子”（or）。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ProbationExclusionCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ProbationExclusionCrime.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第074条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-probation-exclusion.json`](../../../data/semantic_coverage/criminal-probation-exclusion.json)。
