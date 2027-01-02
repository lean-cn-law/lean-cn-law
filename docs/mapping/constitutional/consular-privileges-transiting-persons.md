## 《领事特权与豁免条例》第二十三条：过境或者逗留期间享有豁免和不受侵犯的人员

《中华人民共和国领事特权与豁免条例》（cn_02_019，1990-10-30 通过并施行）第二十三条规定两类在中国过境或逗留期间享有所必需豁免和不受侵犯的人员。

模块 `CnLaw.Semantics.Constitutional.ConsularPrivileges.TransitingPersons`，命名空间 `CnLaw.Semantics.Constitutional.ConsularPrivileges.TransitingPersons`。与既有 `ConsularPrivileges` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第23条（过境逗留人员） | 属于第(一)项或第(二)项人员之一 → 享有过境或逗留期间所必需的豁免和不受侵犯。 | `art23_transiting_persons_iff`, `art23_transiting_persons_negated_iff`, `art23_transiting_persons_edges` |

**未纳入本模块。** 领事官员身份、途经第三国身份及签证护照的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第23条两项为析取，引文含完整列举项。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.TransitingPersons`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/TransitingPersons.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_019/articles/第023条.md`；全国覆盖登记见 [`data/semantic_coverage/consular-privileges-transiting-persons.json`](../../../data/semantic_coverage/consular-privileges-transiting-persons.json)。
