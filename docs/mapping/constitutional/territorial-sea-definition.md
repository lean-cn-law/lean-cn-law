## 《领海及毗连区法》第二条：领海与陆地领土、内水

《中华人民共和国领海及毗连区法》（cn_02_022，1992-02-25 通过并施行）第二条：中华人民共和国领海为邻接中华人民共和国陆地领土和内水的一带海域。中华人民共和国的陆地领土包括中华人民共和国大陆及其沿海岛屿、台湾及其包括钓鱼岛在内的附属各岛、澎湖列岛、东沙群岛、西沙群岛、中沙群岛、南沙群岛以及其他一切属于中华人民共和国的岛屿。中华人民共和国领海基线向陆地一侧的水域为中华人民共和国的内水。

模块 `CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaDefinition`，命名空间 `CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaDefinition`。与既有 `TerritorialSea` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第2条第1款 | 中国领海为邻接中国陆地领土和内水的一带海域 → 第2条第1款要求成立。 | `art2_territorial_sea_belt_iff`, `art2_territorial_sea_belt_negated_iff`, `art2_territorial_sea_belt_edges` |
| 第2条第2款 | 中国陆地领土包括列举大陆、岛屿、群岛及其他属于中国的岛屿 → 第2条第2款要求成立。 | `art2_land_territory_enumeration_iff`, `art2_land_territory_enumeration_negated_iff`, `art2_land_territory_enumeration_edges` |
| 第2条第3款 | 中国领海基线向陆地一侧水域为中国内水 → 第2条第3款要求成立。 | `art2_internal_waters_definition_iff`, `art2_internal_waters_definition_negated_iff`, `art2_internal_waters_definition_edges` |

**未纳入本模块。** 邻接关系、岛屿范围和基线的具体认定，均由外部规范或事实核定。

**适用说明。** 第2条分三款核验，各为界定性事实。三处模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaDefinition`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaDefinition.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_022/articles/第002条.md`；全国覆盖登记见 [`data/semantic_coverage/territorial-sea-definition.json`](../../../data/semantic_coverage/territorial-sea-definition.json)。
