## 《体育法》第一百零九条：国家机关及其工作人员违法责任

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第一百零九条：国家机关及其工作人员违反本法规定，有下列行为之一的，由其所在单位、主管部门或者上级机关责令改正；对负有责任的领导人员和直接责任人员依法给予处分：（一）对违法行为不依法查处的；（二）侵占、挪用、截留、克扣、私分体育资金的；（三）在组织体育赛事活动时，有违反体育道德和体育赛事规则，弄虚作假、营私舞弊等行为的；（四）其他不依法履行职责的行为。

模块 `CnLaw.Semantics.Administrative.Sports.StateOrganStaffLiability`，命名空间 `CnLaw.Semantics.Administrative.Sports.StateOrganStaffLiability`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第109条（责任） | 国家机关及其工作人员违反本法规定 ∧ 有列举行为之一 ∧ 责令改正 ∧ 对责任人员依法给予处分 → 第109条要求成立。 | `art109_state_organ_staff_liability_iff`, `art109_state_organ_staff_liability_negated_iff`, `art109_state_organ_staff_liability_edges` |

**未纳入本模块。** 四项列举行为的具体认定与处分种类，均由外部规范或事实核定；“之一”按整体核定。

**适用说明。** 第109条为四要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.StateOrganStaffLiability`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.StateOrganStaffLiability.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第109条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-state-organ-staff-liability.json`](../../../data/semantic_coverage/sports-state-organ-staff-liability.json)。
