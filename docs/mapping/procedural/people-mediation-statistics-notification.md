## 《人民调解法》第十条：县级司法行政部门统计与通报

《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）第十条规定县级人民政府司法行政部门应当对本行政区域内人民调解委员会设立情况进行统计，并及时通报所在地基层人民法院委员会及人员组成调整情况。

模块 `CnLaw.Semantics.Procedural.PeopleMediation.StatisticsAndNotification`，命名空间 `CnLaw.Semantics.Procedural.PeopleMediation.StatisticsAndNotification`。与既有 `PeopleMediation` 模块不重复。采用集中版本族 `mediationFamily`（`.enacted2010`）。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第10条（统计与通报） | 统计设立情况 ∧ 及时通报委员会及人员组成调整 → 第10条要求成立。 | `art10_statistics_and_notification_iff`, `art10_statistics_and_notification_negated_iff`, `art10_statistics_and_notification_edges` |

**未纳入本模块。** 统计范围及及时通报范围的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第10条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.PeopleMediation.StatisticsAndNotification`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/StatisticsAndNotification.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_09_009/articles/第010条.md`；全国覆盖登记见 [`data/semantic_coverage/people-mediation-statistics-notification.json`](../../../data/semantic_coverage/people-mediation-statistics-notification.json)。
