## 《非物质文化遗产法》第三十条：支持代表性传承人的措施

《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）第三十条规定县级以上人民政府文化主管部门根据需要采取四项措施支持代表性传承人开展传承、传播活动。

模块 `CnLaw.Semantics.Administrative.IntangibleHeritage.TransmitterSupportMeasures`，命名空间 `CnLaw.Semantics.Administrative.IntangibleHeritage.TransmitterSupportMeasures`。与既有 `IntangibleHeritage` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第30条（支持传承人措施） | 县级以上人民政府文化主管部门 ∧ 根据需要支持代表性传承人开展传承传播活动 ∧ 采取第(一)至(四)项措施之一 → 第30条要求成立。 | `art30_transmitter_support_measures_iff`, `art30_transmitter_support_measures_negated_iff`, `art30_transmitter_support_measures_edges` |

**未纳入本模块。** 文化主管部门、根据需要支持及四项措施的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第30条为文化主管部门与根据需要支持、四项措施择一的合取，引文含完整列举项。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.TransmitterSupportMeasures`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题，引文含完整列举项）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/TransmitterSupportMeasures.lean --check-downstream`（生成 22 个候选：22 有效、0 无效；拦截 22/22，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_056/articles/第030条.md`；全国覆盖登记见 [`data/semantic_coverage/intangible-heritage-transmitter-support.json`](../../../data/semantic_coverage/intangible-heritage-transmitter-support.json)。
