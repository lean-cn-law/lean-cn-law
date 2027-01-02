## 《民用航空法》第一百二十三条：托运人的货物处置权

《中华人民共和国民用航空法》（cn_05_024，2025-12-27 修订，2026-07-01 施行）第一百二十三条分四款规定了托运人的货物处置权、指示通知、承运人责任及托运人权利终止。

模块 `CnLaw.Semantics.Economic.CivilAviation.ConsignorDisposalRights`，命名空间 `CnLaw.Semantics.Economic.CivilAviation.ConsignorDisposalRights`。与既有 `CivilAviation` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第123条第1款前段（处置权） | 履行合同义务 ∧ 行使所列处置权 → 第1款前段要求成立。 | `art123_consignor_disposal_right_iff`, `art123_consignor_disposal_right_negated_iff`, `art123_consignor_disposal_right_edges` |
| 第123条第1款但书（不得致损并偿付费用） | 未因行使权利致承运人或其他托运人损失 ∧ 偿付由此产生的费用 → 第1款但书要求成立。 | `art123_disposal_right_proviso_iff`, `art123_disposal_right_proviso_negated_iff`, `art123_disposal_right_proviso_edges` |
| 第123条第2款（指示不能执行的通知） | 指示不能执行 ∧ 承运人立即通知托运人 → 第2款要求成立。 | `art123_instruction_notification_iff`, `art123_instruction_notification_negated_iff`, `art123_instruction_notification_edges` |
| 第123条第3款（承运人责任） | 按照指示处理货物 ∧ 未要求出示航空货运单 ∧ 给合法持有人造成损失 → 承运人承担责任。 | `art123_carrier_handling_liability_iff`, `art123_carrier_handling_liability_negated_iff`, `art123_carrier_handling_liability_edges` |
| 第123条第3款但书（追偿） | 承担责任不妨碍向托运人追偿 → 第3款但书要求成立。 | `art123_carrier_recovery_iff`, `art123_carrier_recovery_negated_iff`, `art123_carrier_recovery_edges` |
| 第123条第4款（托运人权利终止及恢复） | 收货人权利依第124条开始 ∧ 未（拒绝接受货物 ∨ 承运人无法联系收货人）→ 托运人权利终止。 | `art123_consignor_rights_termination_iff`, `art123_consignor_rights_termination_negated_iff`, `art123_consignor_rights_termination_edges` |

**未纳入本模块。** 履行合同义务、行使处置权、损失、费用、指示不能执行、立即通知、单证出示、合法持有人、追偿及收货人权利开始的认定，均由外部事实或有权解释核定；第124条具体要件不在本模型。

**适用说明。** 分款及分句建模，共用同款完整引文的模型已注明。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.CivilAviation.ConsignorDisposalRights`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/ConsignorDisposalRights.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_024/articles/第123条.md`；全国覆盖登记见 [`data/semantic_coverage/civil-aviation-consignor-disposal-rights.json`](../../../data/semantic_coverage/civil-aviation-consignor-disposal-rights.json)。
