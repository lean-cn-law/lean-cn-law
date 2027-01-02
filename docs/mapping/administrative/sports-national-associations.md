## 《体育法》第六十五条：全国性单项体育协会

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第六十五条：全国性单项体育协会是依法登记的体育社会组织，代表中国参加相应的国际单项体育组织，根据章程加入中华全国体育总会、派代表担任中国奥林匹克委员会委员。全国性单项体育协会负责相应项目的普及与提高，制定相应项目技术规范、竞赛规则、团体标准，规范体育赛事活动。

模块 `CnLaw.Semantics.Administrative.Sports.NationalSportsAssociations`，命名空间 `CnLaw.Semantics.Administrative.Sports.NationalSportsAssociations`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第65条第1款 | 依法登记体育社会组织 ∧ 代表中国参加国际单项体育组织 ∧ 依章程加入体育总会并任奥委会委员 → 第65条要求成立。 | `art65_national_sports_associations_iff`, `art65_national_sports_associations_negated_iff`, `art65_national_sports_associations_edges` |
| 第65条第2款（supporting） | 负责项目普及与提高 ∧ 制定技术规范竞赛规则团体标准 ∧ 规范体育赛事活动；条号款号由定理固定。 | `art65_national_sports_associations_iff`, `art65_supporting_provision` |

**未纳入本模块。** 登记、国际代表、章程入会、普及提高与规范制定的具体认定，均由外部规范或事实核定。

**适用说明。** 第65条为六要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.NationalSportsAssociations`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.NationalSportsAssociations.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第065条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-national-associations.json`](../../../data/semantic_coverage/sports-national-associations.json)。
