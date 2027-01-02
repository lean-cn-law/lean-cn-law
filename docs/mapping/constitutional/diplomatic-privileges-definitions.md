## 《外交特权与豁免条例》第二十八条：用语含义

《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）第二十八条界定使馆馆长、使馆人员、使馆工作人员、使馆外交人员、外交代表、使馆行政技术人员、使馆服务人员、私人服务员及使馆馆舍九项用语。

模块 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Definitions`，命名空间 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Definitions`。与既有 `DiplomaticPrivileges` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第28条（九项用语含义） | 九项用语含义均符合本条定义的 → 第28条要求成立；任一项不符合的不成立。 | `art28_definitions_iff`, `art28_definitions_negated_iff`, `art28_definitions_edges` |

**未纳入本模块。** 各项身份、人员范围及馆舍构成的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第28条九项定义合取建模，引文含完整列举项。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Definitions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/Definitions.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_011/articles/第028条.md`；全国覆盖登记见 [`data/semantic_coverage/diplomatic-privileges-definitions.json`](../../../data/semantic_coverage/diplomatic-privileges-definitions.json)。
