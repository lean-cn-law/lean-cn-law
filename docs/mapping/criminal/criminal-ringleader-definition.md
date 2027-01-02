## 《刑法》第九十七条：首要分子的定义

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第九十七条：本法所称首要分子，是指在犯罪集团或者聚众犯罪中起组织、策划、指挥作用的犯罪分子。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.RingleaderDefinitionCrime` · 命名空间 `CnLaw.Semantics.CriminalRingleaderDefinition`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第97条（首要分子） | 在犯罪集团或者聚众犯罪中 ∧ 起组织、策划、指挥作用的 → 属于首要分子。 | `art97_ringleader_iff`, `art97_ringleader_negated_iff`, `art97_ringleader_edges` |

**未纳入本模块。** “犯罪集团或者聚众犯罪”“起组织、策划、指挥作用”的认定，第26条犯罪集团规定，第97条在各分则条文中的适用，均由外部规范或事实核定。

**适用说明。** 第97条首要分子为二要件合取（第二要件聚合条文明列的三种作用）。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RingleaderDefinitionCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/RingleaderDefinitionCrime.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第097条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-ringleader-definition.json`](../../../data/semantic_coverage/criminal-ringleader-definition.json)。
