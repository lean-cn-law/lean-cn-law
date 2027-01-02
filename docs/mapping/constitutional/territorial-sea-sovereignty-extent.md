## 《领海及毗连区法》第五条：领海主权的空间范围

《中华人民共和国领海及毗连区法》（cn_02_022，1992-02-25 通过并施行）第五条：中华人民共和国对领海的主权及于领海上空、领海的海床及底土。

模块 `CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaSovereigntyExtent`，命名空间 `CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaSovereigntyExtent`。与既有 `TerritorialSea` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第5条（主权范围） | 主权及于领海上空 ∧ 海床 ∧ 底土 → 第5条要求成立。 | `art5_territorial_sea_sovereignty_extent_iff`, `art5_territorial_sea_sovereignty_extent_negated_iff`, `art5_territorial_sea_sovereignty_extent_edges` |

**未纳入本模块。** 主权及于范围的具体认定，均由外部规范或事实核定。

**适用说明。** 第5条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaSovereigntyExtent`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaSovereigntyExtent.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_022/articles/第005条.md`；全国覆盖登记见 [`data/semantic_coverage/territorial-sea-sovereignty-extent.json`](../../../data/semantic_coverage/territorial-sea-sovereignty-extent.json)。
