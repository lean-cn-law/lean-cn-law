## 《领事特权与豁免条例》第二十五条：领事官员不得为私人利益从事职务范围以外职业或商业活动

《中华人民共和国领事特权与豁免条例》（cn_02_019，1990-10-30 通过并施行）第二十五条：领事官员不得在中国境内为私人利益从事任何职务范围以外的职业或者商业活动。

模块 `CnLaw.Semantics.Constitutional.ConsularPrivileges.PrivateOccupationProhibition`，命名空间 `CnLaw.Semantics.Constitutional.ConsularPrivileges.PrivateOccupationProhibition`。与既有 `ConsularPrivileges` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第25条（禁止私人职业商业活动） | 领事官员不得在中国境内为私人利益从事任何职务范围以外职业或商业活动 → 第25条要求成立。 | `art25_private_occupation_prohibition_iff`, `art25_private_occupation_prohibition_negated_iff`, `art25_private_occupation_prohibition_edges` |

**未纳入本模块。** 领事官员身份、职务范围及私人利益职业商业活动的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第25条为单一要件。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.PrivateOccupationProhibition`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/PrivateOccupationProhibition.lean --check-downstream`（生成 2 个候选：2 有效、0 无效；拦截 2/2，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_019/articles/第025条.md`；全国覆盖登记见 [`data/semantic_coverage/consular-privileges-private-occupation-prohibition.json`](../../../data/semantic_coverage/consular-privileges-private-occupation-prohibition.json)。
