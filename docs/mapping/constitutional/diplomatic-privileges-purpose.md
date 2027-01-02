## 《外交特权与豁免条例》第一条：立法目的

《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）第一条：为确定外国驻中国使馆和使馆人员的外交特权与豁免，便于外国驻中国使馆代表其国家有效地执行职务，特制定本条例。

模块 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Purpose`，命名空间 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Purpose`。与既有 `DiplomaticPrivileges` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第1条（立法目的） | 确定外国驻中国使馆和使馆人员的外交特权与豁免 ∧ 便于外国驻中国使馆代表其国家有效执行职务 → 第1条要求成立。 | `art1_purpose_iff`, `art1_purpose_negated_iff`, `art1_purpose_edges` |

**未纳入本模块。** 两项目的实现及具体认定，均由外部事实或有权解释核定。

**适用说明。** 第1条为两项目的合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Purpose`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/Purpose.lean --check-downstream`（生成 5 个候选：5 有效、0 无效；拦截 5/5，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_011/articles/第001条.md`；全国覆盖登记见 [`data/semantic_coverage/diplomatic-privileges-purpose.json`](../../../data/semantic_coverage/diplomatic-privileges-purpose.json)。
