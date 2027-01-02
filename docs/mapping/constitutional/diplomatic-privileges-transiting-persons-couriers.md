## 《外交特权与豁免条例》第二十二条：过境或逗留人员及第三国外交信使

《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）第二十二条规定三类在中国过境或逗留人员享有必需豁免和不受侵犯，以及途经中国的第三国外交信使及邮袋参照第10、11条办理。

模块 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.TransitingPersonsAndCouriers`，命名空间 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.TransitingPersonsAndCouriers`。与既有 `DiplomaticPrivileges` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第22条第1款（过境逗留人员） | 属于第(一)至(三)项人员之一 → 享有过境或逗留期间所必需的豁免和不受侵犯。 | `art22_transiting_persons_iff`, `art22_transiting_persons_negated_iff`, `art22_transiting_persons_edges` |
| 第22条第2款（第三国外交信使） | 途经中国的第三国外交信使及其外交邮袋 ∧ 参照第10、11条规定办理 → 第2款要求成立。 | `art22_third_state_courier_reference_iff`, `art22_third_state_courier_reference_negated_iff`, `art22_third_state_courier_reference_edges` |

**未纳入本模块。** 三类人员身份、第三国外交信使及按第10、11条办理的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模，第1款引文含完整列举项。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.TransitingPersonsAndCouriers`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/TransitingPersonsAndCouriers.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_011/articles/第022条.md`；全国覆盖登记见 [`data/semantic_coverage/diplomatic-privileges-transiting-persons-couriers.json`](../../../data/semantic_coverage/diplomatic-privileges-transiting-persons-couriers.json)。
