## 《献血法》第八条：血站性质、设立审批与条件

《中华人民共和国献血法》（cn_04_032，1997-12-29 通过，1998-10-01 施行）第八条规定血站的性质与职能、设立审批、为献血者提供条件及设立条件与管理方法的制定。

模块 `CnLaw.Semantics.Administrative.BloodDonation.BloodStationEstablishmentAndConditions`，命名空间 `CnLaw.Semantics.Administrative.BloodDonation.BloodStationEstablishmentAndConditions`。与既有 `BloodDonation` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第8条第一句（血站性质） | 采集、提供临床用血的机构 ∧ 不以营利为目的的公益性组织 → 第一句要求成立。 | `art8_blood_station_nature_iff`, `art8_blood_station_nature_negated_iff`, `art8_blood_station_nature_edges` |
| 第8条第二句（设立审批） | 设立血站向公民采集血液 ∧ 经国务院卫生行政部门或者省级卫生行政部门批准 → 第二句要求成立。 | `art8_blood_station_approval_iff`, `art8_blood_station_approval_negated_iff`, `art8_blood_station_approval_edges` |
| 第8条第三句（献血者条件） | 为献血者提供各种安全、卫生、便利的条件 → 第三句要求成立。 | `art8_donor_conditions_iff`, `art8_donor_conditions_negated_iff`, `art8_donor_conditions_edges` |
| 第8条第四句（设立条件与管理方法） | 血站设立条件和管理办法由国务院卫生行政部门制定 → 第四句要求成立。 | `art8_station_measures_iff`, `art8_station_measures_negated_iff`, `art8_station_measures_edges` |

**未纳入本模块。** 血站职能、公益性非营利性质、设立采集行为、批准机关、安全卫生便利条件及国务院卫生行政部门制定事项的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分句建模，四句共用第8条完整引文。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.BloodDonation.BloodStationEstablishmentAndConditions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/BloodStationEstablishmentAndConditions.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_032/articles/第008条.md`；全国覆盖登记见 [`data/semantic_coverage/blood-donation-station-establishment.json`](../../../data/semantic_coverage/blood-donation-station-establishment.json)。
