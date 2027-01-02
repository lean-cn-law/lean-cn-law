## 《体育法》第十九条：社会体育指导员制度

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第十九条：国家实行社会体育指导员制度。社会体育指导员对全民健身活动进行指导。社会体育指导员管理办法由国务院体育行政部门规定。

模块 `CnLaw.Semantics.Administrative.Sports.SocialSportsInstructors`，命名空间 `CnLaw.Semantics.Administrative.Sports.SocialSportsInstructors`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第19条第1款 | 实行社会体育指导员制度 ∧ 社会体育指导员对全民健身活动进行指导 → 第19条要求成立。 | `art19_social_sports_instructors_iff`, `art19_social_sports_instructors_negated_iff`, `art19_social_sports_instructors_edges` |
| 第19条第2款（supporting） | 国务院体育行政部门规定社会体育指导员管理办法；条号款号由定理固定。 | `art19_social_sports_instructors_iff`, `art19_supporting_provision` |

**未纳入本模块。** 社会体育指导员资格、指导活动及管理办法的具体认定，均由外部规范或事实核定。

**适用说明。** 第19条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.SocialSportsInstructors`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SocialSportsInstructors.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第019条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-social-instructors.json`](../../../data/semantic_coverage/sports-social-instructors.json)。
