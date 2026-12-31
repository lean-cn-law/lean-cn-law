## 《海上交通安全法》第七十四条：遇险应变与弃船义务

《中华人民共和国海上交通安全法》（cn_04_005，2021-04-29 修订，2021-09-01 施行）第七十四条：遇险的船舶、海上设施及其所有人、经营人或者管理人应当采取有效措施防止、减少生命财产损失和海洋环境污染。船舶遇险时，乘客应当服从船长指挥，配合采取相关应急措施。乘客有权获知必要的险情信息。船长决定弃船时，应当组织乘客、船员依次离船，并尽力抢救法定航行资料。船长应当最后离船。

模块 `CnLaw.Semantics.Administrative.MaritimeTraffic.DistressResponseDuties`，命名空间 `CnLaw.Semantics.Administrative.MaritimeTraffic.DistressResponseDuties`。与既有 `MaritimeTraffic` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第74条第1款 | 遇险 ∧ 所有人经营人或管理人 ∧ 采取有效措施防止减少损失和污染 → 第74条第1款要求成立。 | `art74_owner_prevent_loss_iff`, `art74_owner_prevent_loss_negated_iff`, `art74_owner_prevent_loss_edges` |
| 第74条第2款 | 船舶遇险 ∧ 乘客服从指挥配合应急 ∧ 乘客有权获知必要险情信息 → 第74条第2款要求成立。 | `art74_passenger_cooperation_iff`, `art74_passenger_cooperation_negated_iff`, `art74_passenger_cooperation_edges` |
| 第74条第3款 | 船长决定弃船 ∧ 组织乘客船员依次离船 ∧ 尽力抢救法定航行资料 ∧ 船长最后离船 → 第74条第3款要求成立。 | `art74_captain_abandon_ship_iff`, `art74_captain_abandon_ship_negated_iff`, `art74_captain_abandon_ship_edges` |

**未纳入本模块。** 遇险、义务主体、有效措施、乘客配合与知情权、弃船组织与船长最后离船的具体认定，均由外部规范或事实核定。

**适用说明。** 第74条分三款核验，均为合取要件。三处模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.MaritimeTraffic.DistressResponseDuties`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.MaritimeTraffic.DistressResponseDuties.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_005/articles/第074条.md`；全国覆盖登记见 [`data/semantic_coverage/maritime-distress-response.json`](../../../data/semantic_coverage/maritime-distress-response.json)。
