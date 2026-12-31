## 《领海及毗连区法》第十二条：外国航空器进入领海上空

《中华人民共和国领海及毗连区法》（cn_02_022，1992-02-25 通过并施行）第十二条：外国航空器只有根据该国政府与中华人民共和国政府签订的协定、协议，或者经中华人民共和国政府或者其授权的机关批准或者接受，方可进入中华人民共和国领海上空。

模块 `CnLaw.Semantics.Constitutional.TerritorialSea.ForeignAircraftEntry`，命名空间 `CnLaw.Semantics.Constitutional.TerritorialSea.ForeignAircraftEntry`。与既有 `TerritorialSea` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第12条（航空器进入） | 外国航空器进入中国领海上空 ∧ （政府间协定 ∨ 经中国政府或授权机关批准/接受）→ 第12条要求成立。 | `art12_foreign_aircraft_entry_iff`, `art12_foreign_aircraft_entry_negated_iff`, `art12_foreign_aircraft_entry_edges` |

**未纳入本模块。** 协定、批准与进入的具体认定，均由外部规范或事实核定。

**适用说明。** 第12条为进入事实与“协定 ∨ 批准接受”条件的合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.TerritorialSea.ForeignAircraftEntry`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.TerritorialSea.ForeignAircraftEntry.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_022/articles/第012条.md`；全国覆盖登记见 [`data/semantic_coverage/territorial-sea-foreign-aircraft-entry.json`](../../../data/semantic_coverage/territorial-sea-foreign-aircraft-entry.json)。
