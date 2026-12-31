## 《领海及毗连区法》第十三条：毗连区管制权

《中华人民共和国领海及毗连区法》（cn_02_022，1992-02-25 通过并施行）第十三条：中华人民共和国有权在毗连区内，为防止和惩处在其陆地领土、内水或者领海内违反有关安全、海关、财政、卫生或者入境出境管理的法律、法规的行为行使管制权。

模块 `CnLaw.Semantics.Constitutional.TerritorialSea.ContiguousZoneControlRights`，命名空间 `CnLaw.Semantics.Constitutional.TerritorialSea.ContiguousZoneControlRights`。与既有 `TerritorialSea` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第13条（毗连区管制权） | 中国在毗连区内行使管制权 ∧ 为防止惩处在中国陆地领土、内水或领海内违反所列法律法规的行为 → 第13条要求成立。 | `art13_contiguous_zone_control_iff`, `art13_contiguous_zone_control_negated_iff`, `art13_contiguous_zone_control_edges` |

**未纳入本模块。** 管制权与所列违法行为的认定，均由外部规范或事实核定。

**适用说明。** 第13条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.TerritorialSea.ContiguousZoneControlRights`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.TerritorialSea.ContiguousZoneControlRights.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_022/articles/第013条.md`；全国覆盖登记见 [`data/semantic_coverage/territorial-sea-contiguous-control.json`](../../../data/semantic_coverage/territorial-sea-contiguous-control.json)。
