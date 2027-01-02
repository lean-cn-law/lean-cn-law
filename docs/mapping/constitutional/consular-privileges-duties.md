## 《领事特权与豁免条例》第二十四条：享有领事特权与豁免人员的义务

《中华人民共和国领事特权与豁免条例》（cn_02_019，1990-10-30 通过并施行）第二十四条规定享有领事特权与豁免的人员应当尊重中国法律法规、不得干涉中国内政、不得将馆舍和寓所充作与执行领事职务不相符合的用途。

模块 `CnLaw.Semantics.Constitutional.ConsularPrivileges.DutiesOfPersonsEnjoyingPrivileges`，命名空间 `CnLaw.Semantics.Constitutional.ConsularPrivileges.DutiesOfPersonsEnjoyingPrivileges`。与既有 `ConsularPrivileges` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第24条（三项义务） | 尊重中国法律法规 ∧ 不干涉中国内政 ∧ 不将馆舍寓所充作与执行领事职务不相符合用途 → 第24条要求成立。 | `art24_duties_iff`, `art24_duties_negated_iff`, `art24_duties_edges` |

**未纳入本模块。** 尊重法律法规、不干涉内政及不相符用途的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第24条为三项义务合取，引文含完整列举项。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.DutiesOfPersonsEnjoyingPrivileges`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/DutiesOfPersonsEnjoyingPrivileges.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_019/articles/第024条.md`；全国覆盖登记见 [`data/semantic_coverage/consular-privileges-duties.json`](../../../data/semantic_coverage/consular-privileges-duties.json)。
