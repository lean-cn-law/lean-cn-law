## 《刑法》第一百三十三条之一：危险驾驶罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百三十三条之一：在道路上驾驶机动车，追逐竞驶情节恶劣、醉酒驾驶、校车或旅客运输严重超载或严重超速、违规运输危险化学品危及公共安全，四项情形之一的，处拘役，并处罚金；机动车所有人、管理人对前款第三项、第四项行为负有直接责任的，依照前款的规定处罚；同时构成其他犯罪的，依照处罚较重的规定定罪处罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.DrunkDrivingCrime` · 命名空间 `CnLaw.Semantics.CriminalDrunkDriving`。与同章其他条文（第116–126、129–132条）分属不同条文，不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百三十三条之一第1款（构成要件，四项情形择一） | 在道路上驾驶机动车 ∧（追逐竞驶情节恶劣 ∨ 醉酒驾驶 ∨ 校车或旅客运输严重超载或严重超速 ∨ 违规运输危险化学品危及公共安全）→ 构成要件成立；四项情形均不成立或未在道路上驾驶机动车的不成立。 | `art133_1_drunk_driving_elements_iff`, `art133_1_drunk_driving_elements_negated_iff`, `art133_1_drunk_driving_elements_edges` |
| 第一百三十三条之一第2款（所有人、管理人责任） | 机动车所有人、管理人 ∧ 对前款第三项、第四项行为负有直接责任 → 依照前款的规定处罚。 | `art133_1_owner_manager_liability_iff`, `art133_1_owner_manager_liability_negated_iff`, `art133_1_owner_manager_liability_edges` |

**未纳入本模块。** 本条法定刑仅为拘役并处罚金，不设有期徒刑档，故无有期徒刑幅度模型。拘役（第42条 1 至 6 个月）、罚金数额，第三款“同时构成其他犯罪的，依照处罚较重的规定定罪处罚”的择一重，与交通肇事罪（第133条）等罪的竞合，“道路”“机动车”“追逐竞驶，情节恶劣”“醉酒”“严重超过额定乘员载客”“严重超过规定时速”“危险化学品”“危及公共安全”“直接责任”的认定，自首立功与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第133条之一第1款以“在道路上驾驶机动车”为共同前提，再以四项情形择一（追逐竞驶情节恶劣、醉酒驾驶、校车或旅客运输严重超载或严重超速、违规运输危险化学品危及公共安全）；第2款将机动车所有人、管理人对第1款第三项、第四项行为的直接责任依照前款处罚（第1款第一项、第二项不适用第2款）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DrunkDrivingCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DrunkDrivingCrime.lean --check-downstream`（生成 24 个候选：22 有效、2 无效；拦截 22/22，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第133条之一.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-drunk-driving.json`](../../../data/semantic_coverage/criminal-drunk-driving.json)。
