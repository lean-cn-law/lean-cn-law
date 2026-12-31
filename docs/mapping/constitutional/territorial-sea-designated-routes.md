## 《领海及毗连区法》第九条：指定航道与分道通航制

《中华人民共和国领海及毗连区法》（cn_02_022，1992-02-25 通过并施行）第九条：为维护航行安全和其他特殊需要，中华人民共和国政府可以要求通过中华人民共和国领海的外国船舶使用指定的航道或者依照规定的分道通航制航行，具体办法由中华人民共和国政府或者其有关主管部门公布。

模块 `CnLaw.Semantics.Constitutional.TerritorialSea.DesignatedSeaRoutes`，命名空间 `CnLaw.Semantics.Constitutional.TerritorialSea.DesignatedSeaRoutes`。与既有 `TerritorialSea` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第9条（指定航道） | 为航行安全与其他特殊需要 ∧ 要求外国船舶使用指定航道或分道通航制 ∧ 具体办法由政府或主管部门公布 → 第9条要求成立。 | `art9_designated_sea_routes_iff`, `art9_designated_sea_routes_negated_iff`, `art9_designated_sea_routes_edges` |

**未纳入本模块。** 航行安全需要、指定航道或分道通航制要求与公布主体的具体认定，均由外部规范或事实核定。

**适用说明。** 第9条为三要件合取；“可以”作为裁量要求入参。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.TerritorialSea.DesignatedSeaRoutes`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.TerritorialSea.DesignatedSeaRoutes.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_022/articles/第009条.md`；全国覆盖登记见 [`data/semantic_coverage/territorial-sea-designated-routes.json`](../../../data/semantic_coverage/territorial-sea-designated-routes.json)。
