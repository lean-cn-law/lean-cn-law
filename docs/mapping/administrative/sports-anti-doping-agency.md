## 《体育法》第五十七条：反兴奋剂机构

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第五十七条：国家设立反兴奋剂机构。反兴奋剂机构及其检查人员依照法定程序开展检查，有关单位和人员应当予以配合，任何单位和个人不得干涉。反兴奋剂机构依法公开反兴奋剂信息，并接受社会监督。

模块 `CnLaw.Semantics.Administrative.Sports.AntiDopingAgency`，命名空间 `CnLaw.Semantics.Administrative.Sports.AntiDopingAgency`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第57条第1款 | 设立反兴奋剂机构 ∧ 依法定程序开展检查 ∧ 有关单位和人员配合 ∧ 无任何单位和个人干涉 → 第57条要求成立。 | `art57_anti_doping_agency_iff`, `art57_anti_doping_agency_negated_iff`, `art57_anti_doping_agency_edges` |
| 第57条第2款（supporting） | 依法公开反兴奋剂信息 ∧ 接受社会监督；条号款号由定理固定。 | `art57_anti_doping_agency_iff`, `art57_supporting_provision` |

**未纳入本模块。** 检查程序、配合、干涉与信息公开监督的具体认定，均由外部规范或事实核定。

**适用说明。** 第57条为六要件合取；“不得干涉”作为无干涉的事实入参。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.AntiDopingAgency`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AntiDopingAgency.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第057条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-anti-doping-agency.json`](../../../data/semantic_coverage/sports-anti-doping-agency.json)。
