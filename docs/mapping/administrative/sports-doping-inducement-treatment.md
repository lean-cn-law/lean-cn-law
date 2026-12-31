## 《体育法》第一百一十八条：组织、强迫、欺骗、教唆、引诱及提供兴奋剂的责任

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第一百一十八条：组织、强迫、欺骗、教唆、引诱运动员在体育运动中使用兴奋剂的，由国务院体育行政部门或者省、自治区、直辖市人民政府体育行政部门没收非法持有的兴奋剂；直接负责的主管人员和其他直接责任人员四年内不得从事体育管理工作和运动员辅助工作；情节严重的，终身不得从事体育管理工作和运动员辅助工作。向运动员提供或者变相提供兴奋剂的，由国务院体育行政部门或者省、自治区、直辖市人民政府体育行政部门没收非法持有的兴奋剂，并处五万元以上五十万元以下的罚款；有违法所得的，没收违法所得；并给予禁止一定年限直至终身从事体育管理工作和运动员辅助工作的处罚。

模块 `CnLaw.Semantics.Administrative.Sports.DopingInducementTreatment`，命名空间 `CnLaw.Semantics.Administrative.Sports.DopingInducementTreatment`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第118条第1款 | 组织等引诱使用兴奋剂 ∧ 没收非法兴奋剂 ∧ 直接责任人员四年内禁业 ∧ 情节严重终身禁业 → 第118条第1款要求成立。 | `art118_organizing_doping_liability_iff`, `art118_organizing_doping_liability_negated_iff`, `art118_organizing_doping_liability_edges` |
| 第118条第2款 | 提供或变相提供兴奋剂 ∧ 没收非法兴奋剂 ∧ 没收违法所得 ∧ 禁止一定年限直至终身禁业 → 第118条第2款要求成立。 | `art118_providing_doping_liability_iff`, `art118_providing_doping_liability_negated_iff`, `art118_providing_doping_liability_edges` |
| 第118条第2款（罚款） | 没收并处五万元以上五十万元以下罚款；按分精确检验区间 5000000–50000000 分（含两端）。 | `art118_providing_penalty_iff` |

**未纳入本模块。** 行为、没收、禁业期限、违法所得及情节严重的具体认定，均由外部规范或事实核定。

**适用说明。** 第118条分两款核验：第1款为四要件合取；第2款为四要件合取加罚款精确区间。两处主模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.DopingInducementTreatment`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.DopingInducementTreatment.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第118条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-doping-inducement-treatment.json`](../../../data/semantic_coverage/sports-doping-inducement-treatment.json)。
