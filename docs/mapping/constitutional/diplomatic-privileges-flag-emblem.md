## 《外交特权与豁免条例》第三条：使馆馆舍和馆长交通工具上使用派遣国国旗或国徽

《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）第三条：使馆及其馆长有权在使馆馆舍和使馆馆长交通工具上，使用派遣国的国旗或者国徽。

模块 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FlagAndEmblemUse`，命名空间 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FlagAndEmblemUse`。与既有 `DiplomaticPrivileges` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第3条（国旗国徽使用权） | 使用派遣国国旗或国徽 ∧ 在使馆馆舍和馆长交通工具上 → 第3条要求成立。 | `art3_flag_and_emblem_use_iff`, `art3_flag_and_emblem_use_negated_iff`, `art3_flag_and_emblem_use_edges` |

**未纳入本模块。** 国旗国徽使用、使馆馆舍与馆长交通工具的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第3条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FlagAndEmblemUse`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/FlagAndEmblemUse.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_011/articles/第003条.md`；全国覆盖登记见 [`data/semantic_coverage/diplomatic-privileges-flag-emblem.json`](../../../data/semantic_coverage/diplomatic-privileges-flag-emblem.json)。
