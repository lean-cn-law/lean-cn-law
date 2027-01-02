## 《外交特权与豁免条例》第十一条：外交信使、临时信使与机长转递外交邮袋

《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）第十一条规定外交信使证明书与不可侵犯、临时信使同等豁免及机长转递外交邮袋的规则。

模块 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticCouriersAndBags`，命名空间 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticCouriersAndBags`。与既有 `DiplomaticPrivileges` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第11条第1款第一句（信使证明书） | 外交信使持有派遣国主管机关信使证明书 → 要求成立。 | `art11_courier_certificate_iff`, `art11_courier_certificate_negated_iff`, `art11_courier_certificate_edges` |
| 第11条第1款第二句（人身不可侵犯） | 外交信使人身不受侵犯且不受逮捕或者拘留 → 要求成立。 | `art11_courier_inviolability_iff`, `art11_courier_inviolability_negated_iff`, `art11_courier_inviolability_edges` |
| 第11条第2款（临时信使） | 持有临时信使证明书 ∧ 负责携带外交邮袋期间 ∧ 享有与外交信使同等豁免 → 第2款要求成立。 | `art11_temporary_courier_immunity_iff`, `art11_temporary_courier_immunity_negated_iff`, `art11_temporary_courier_immunity_edges` |
| 第11条第3款第一句（机长受托转递） | 机长受委托转递外交邮袋 ∧ 持有注明件数的委托国官方证明文件 → 第1句要求成立。 | `art11_captain_transmission_iff`, `art11_captain_transmission_negated_iff`, `art11_captain_transmission_edges` |
| 第11条第3款第二句（不得视为信使） | 机长不得视为外交信使 → 第2句要求成立。 | `art11_captain_not_courier_iff`, `art11_captain_not_courier_negated_iff`, `art11_captain_not_courier_edges` |
| 第11条第3款第三句（使馆接交） | 使馆派使馆人员向机长接交外交邮袋 → 第3句要求成立。 | `art11_embassy_receives_bag_iff`, `art11_embassy_receives_bag_negated_iff`, `art11_embassy_receives_bag_edges` |

**未纳入本模块。** 证明书、人身不可侵犯、临时信使豁免、机长转递与接交的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款及分句建模，共用各款完整引文。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticCouriersAndBags`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/DiplomaticCouriersAndBags.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_011/articles/第011条.md`；全国覆盖登记见 [`data/semantic_coverage/diplomatic-privileges-couriers-bags.json`](../../../data/semantic_coverage/diplomatic-privileges-couriers-bags.json)。
