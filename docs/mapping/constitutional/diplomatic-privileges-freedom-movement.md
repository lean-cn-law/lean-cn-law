## 《外交特权与豁免条例》第七条：使馆人员的行动和旅行自由

《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）第七条：使馆人员在中国境内有行动和旅行的自由，中国政府规定禁止或者限制进入的区域除外。

模块 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FreedomOfMovement`，命名空间 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FreedomOfMovement`。与既有 `DiplomaticPrivileges` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第7条（行动旅行自由） | 使馆人员在中国境内有行动和旅行自由 ∧ 不属于禁限区域 → 第7条要求成立。 | `art7_freedom_of_movement_iff`, `art7_freedom_of_movement_negated_iff`, `art7_freedom_of_movement_edges` |

**未纳入本模块。** 使馆人员范围、行动旅行自由与禁止限制区域的认定，均由外部事实或有权解释核定。

**适用说明。** 第7条为自由与例外排除的合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FreedomOfMovement`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/FreedomOfMovement.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_011/articles/第007条.md`；全国覆盖登记见 [`data/semantic_coverage/diplomatic-privileges-freedom-movement.json`](../../../data/semantic_coverage/diplomatic-privileges-freedom-movement.json)。
