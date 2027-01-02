## 《集会游行示威法》第二十九条：刑事责任的转致规定

《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）第二十九条分五款将举行集会、游行、示威中的犯罪行为、携带武器管制刀具或爆炸物、未申请或偏离许可且拒不服从解散命令严重破坏社会秩序、包围冲击国家机关致使公务或国事活动不能进行、占领公共场所或聚众堵塞交通严重破坏秩序等行为，转致依照刑法追究刑事责任。

模块 `CnLaw.Semantics.Constitutional.Assembly.CriminalLiabilityReferral`，命名空间 `CnLaw.Semantics.Constitutional.Assembly.CriminalLiabilityReferral`。与既有 `Assembly` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第29条第1款（犯罪行为） | 举行集会、游行、示威有犯罪行为 ∧ 依照刑法追究刑事责任 → 第1款要求成立。 | `art29_holding_with_crime_iff`, `art29_holding_with_crime_negated_iff`, `art29_holding_with_crime_edges` |
| 第29条第2款（携带武器等） | 携带武器、管制刀具或者爆炸物 ∧ 依照刑法追究刑事责任 → 第2款要求成立。 | `art29_carrying_weapons_iff`, `art29_carrying_weapons_negated_iff`, `art29_carrying_weapons_edges` |
| 第29条第3款（未申请或偏离许可等） | 未申请或申请未获许可或未按许可起止时间、地点、路线进行 ∧ 拒不服从解散命令 ∧ 严重破坏社会秩序 ∧ 对负责人和直接责任人员依照刑法追究刑事责任 → 第3款要求成立。 | `art29_unauthorised_or_deviating_conduct_iff`, `art29_unauthorised_or_deviating_conduct_negated_iff`, `art29_unauthorised_or_deviating_conduct_edges` |
| 第29条第4款（包围冲击国家机关） | 包围、冲击国家机关 ∧ 致使公务或国事活动不能正常进行 ∧ 对负责人和直接责任人员依照刑法追究刑事责任 → 第4款要求成立。 | `art29_surrounding_or_attacking_organs_iff`, `art29_surrounding_or_attacking_organs_negated_iff`, `art29_surrounding_or_attacking_organs_edges` |
| 第29条第5款（占领公共场所等） | 占领公共场所、拦截车辆行人或者聚众堵塞交通 ∧ 严重破坏公共场所秩序或交通秩序 ∧ 对负责人和直接责任人员依照刑法追究刑事责任 → 第5款要求成立。 | `art29_occupying_places_or_blocking_traffic_iff`, `art29_occupying_places_or_blocking_traffic_negated_iff`, `art29_occupying_places_or_blocking_traffic_edges` |

**未纳入本模块。** 犯罪行为、携带物品、未申请或偏离许可、严重破坏秩序、致使活动不能正常进行及刑事责任的具体认定，均由外部事实或有权解释核定；具体罪名与刑罚依刑法另行认定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。本 PR 与 #5112–#5126 一并覆盖原未登记的 15 条，使《集会游行示威法》覆盖达到 36/36。

**验证。** `lake build CnLaw.Semantics.Constitutional.Assembly.CriminalLiabilityReferral`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/CriminalLiabilityReferral.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_015/articles/第029条.md`；全国覆盖登记见 [`data/semantic_coverage/assembly-criminal-liability.json`](../../../data/semantic_coverage/assembly-criminal-liability.json)。
