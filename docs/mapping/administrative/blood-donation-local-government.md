## 《献血法》第三条：地方各级人民政府的领导职责

《中华人民共和国献血法》（cn_04_032，1997-12-29 通过，1998-10-01 施行）第三条：地方各级人民政府领导本行政区域内的献血工作，统一规划并负责组织、协调有关部门共同做好献血工作。

模块 `CnLaw.Semantics.Administrative.BloodDonation.LocalGovernmentLeadership`，命名空间 `CnLaw.Semantics.Administrative.BloodDonation.LocalGovernmentLeadership`。与既有 `BloodDonation` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第3条（地方政府领导职责） | 领导本行政区域内献血工作 ∧ 统一规划 ∧ 负责组织、协调有关部门共同做好献血工作 → 第3条要求成立。 | `art3_local_government_leadership_iff`, `art3_local_government_leadership_negated_iff`, `art3_local_government_leadership_edges` |

**未纳入本模块。** 领导、规划与组织协调职责的具体履行及认定，均由外部事实或有权解释核定。

**适用说明。** 第3条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.BloodDonation.LocalGovernmentLeadership`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/LocalGovernmentLeadership.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_032/articles/第003条.md`；全国覆盖登记见 [`data/semantic_coverage/blood-donation-local-government.json`](../../../data/semantic_coverage/blood-donation-local-government.json)。
