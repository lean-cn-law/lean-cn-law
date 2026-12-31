## 《体育法》第四十五条：运动员注册与交流

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第四十五条：国家依法保障运动员选择注册与交流的权利。运动员可以参加单项体育协会的注册，并按照有关规定进行交流。

模块 `CnLaw.Semantics.Administrative.Sports.AthleteRegistrationAndTransfer`，命名空间 `CnLaw.Semantics.Administrative.Sports.AthleteRegistrationAndTransfer`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第45条第1款 | 国家依法保障运动员选择注册与交流的权利 → 第45条要求成立。 | `art45_athlete_registration_transfer_iff`, `art45_athlete_registration_transfer_negated_iff`, `art45_athlete_registration_transfer_edges` |
| 第45条第2款（supporting） | 运动员可以参加单项体育协会注册并按照有关规定进行交流；条号款号由定理固定。 | `art45_athlete_registration_transfer_iff`, `art45_supporting_provision` |

**未纳入本模块。** 选择注册与交流权及注册交流规则的具体认定，均由外部规范或事实核定。

**适用说明。** 第45条为两要件合取；第二款为授权性规范。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.AthleteRegistrationAndTransfer`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AthleteRegistrationAndTransfer.lean --check-downstream`（生成 8 个候选：8 有效、0 无效；拦截 8/8，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第045条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-athlete-registration-transfer.json`](../../../data/semantic_coverage/sports-athlete-registration-transfer.json)。
