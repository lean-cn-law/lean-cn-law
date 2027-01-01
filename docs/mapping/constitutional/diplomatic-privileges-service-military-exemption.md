## 《外交特权与豁免条例》第十七条：免除个人和公共劳务以及军事义务

《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）第十七条：外交代表免除一切个人和公共劳务以及军事义务。

模块 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.ExemptionFromServicesAndMilitaryObligations`，命名空间 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.ExemptionFromServicesAndMilitaryObligations`。与既有 `DiplomaticPrivileges` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第17条（劳务与军事义务免除） | 外交代表免除一切个人和公共劳务以及军事义务 → 第17条要求成立。 | `art17_service_military_exemption_iff`, `art17_service_military_exemption_negated_iff`, `art17_service_military_exemption_edges` |

**未纳入本模块。** 外交代表身份、劳务与军事义务范围的认定，均由外部事实或有权解释核定。

**适用说明。** 第17条为单一要件。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.ExemptionFromServicesAndMilitaryObligations`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/ExemptionFromServicesAndMilitaryObligations.lean --check-downstream`（生成 2 个候选：2 有效、0 无效；拦截 2/2，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_011/articles/第017条.md`；全国覆盖登记见 [`data/semantic_coverage/diplomatic-privileges-service-military-exemption.json`](../../../data/semantic_coverage/diplomatic-privileges-service-military-exemption.json)。
