## 《体育法》第五条：公民平等参与体育活动的权利与特别保障

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第五条：国家依法保障公民平等参与体育活动的权利，对未成年人、妇女、老年人、残疾人等参加体育活动的权利给予特别保障。

模块 `CnLaw.Semantics.Administrative.Sports.EqualParticipationRights`，命名空间 `CnLaw.Semantics.Administrative.Sports.EqualParticipationRights`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第5条（平等参与与特别保障） | 国家依法保障公民平等参与体育活动的权利 ∧ 对未成年人、妇女、老年人、残疾人等参加体育活动的权利给予特别保障 → 第5条要求成立。 | `art5_equal_participation_rights_iff`, `art5_equal_participation_rights_negated_iff`, `art5_equal_participation_rights_edges` |

**未纳入本模块。** 平等参与权与特别保障的具体认定，均由外部规范或事实核定。

**适用说明。** 第5条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.EqualParticipationRights`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.EqualParticipationRights.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第005条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-equal-participation-rights.json`](../../../data/semantic_coverage/sports-equal-participation-rights.json)。
