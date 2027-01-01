## 《领事特权与豁免条例》第十一条：领事信使、临时信使与机长船长转递领事邮袋

《中华人民共和国领事特权与豁免条例》（cn_02_019，1990-10-30 通过并施行）第十一条规定领事信使国籍与证明书及不可侵犯、临时信使同等豁免，以及商业飞机机长或商业船舶船长转递领事邮袋和领馆接交的规则。

模块 `CnLaw.Semantics.Constitutional.ConsularPrivileges.ConsularCouriersAndBags`，命名空间 `CnLaw.Semantics.Constitutional.ConsularPrivileges.ConsularCouriersAndBags`。与既有 `ConsularPrivileges` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第11条第1款第一句（国籍与永居） | 领事信使具有派遣国国籍 ∧ 非在中国永久居留 → 要求成立。 | `art11_courier_nationality_iff`, `art11_courier_nationality_negated_iff`, `art11_courier_nationality_edges` |
| 第11条第1款第二句（信使证明书） | 持有派遣国主管机关信使证明书 → 要求成立。 | `art11_courier_certificate_iff`, `art11_courier_certificate_negated_iff`, `art11_courier_certificate_edges` |
| 第11条第1款第三句（人身不可侵犯） | 领事信使人身不受侵犯且不受逮捕或者拘留 → 要求成立。 | `art11_courier_inviolability_iff`, `art11_courier_inviolability_negated_iff`, `art11_courier_inviolability_edges` |
| 第11条第2款（临时信使） | 临时信使证明书 ∧ 负责携带领事邮袋期间 ∧ 享有同等豁免 → 第2款要求成立。 | `art11_temporary_courier_immunity_iff`, `art11_temporary_courier_immunity_negated_iff`, `art11_temporary_courier_immunity_edges` |
| 第11条第3款第一句（机长船长受托转递） | 受委托转递领事邮袋 ∧ 持有注明件数的委托国官方证明文件 → 第1句要求成立。 | `art11_captain_transmission_iff`, `art11_captain_transmission_negated_iff`, `art11_captain_transmission_edges` |
| 第11条第3款第二句（不得视为信使） | 机长或船长不得视为领事信使 → 第2句要求成立。 | `art11_captain_not_courier_iff`, `art11_captain_not_courier_negated_iff`, `art11_captain_not_courier_edges` |
| 第11条第3款第三句（领馆接交） | 经与中国地方人民政府主管机关商定 ∧ 领馆派领馆成员接交领事邮袋 → 第3句要求成立。 | `art11_consular_post_receives_bag_iff`, `art11_consular_post_receives_bag_negated_iff`, `art11_consular_post_receives_bag_edges` |

**未纳入本模块。** 证明书、人身不可侵犯、临时信使豁免、机长船长转递及接交的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款及分句建模，共用各款完整引文。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.ConsularCouriersAndBags`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/ConsularCouriersAndBags.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_019/articles/第011条.md`；全国覆盖登记见 [`data/semantic_coverage/consular-privileges-couriers-bags.json`](../../../data/semantic_coverage/consular-privileges-couriers-bags.json)。
