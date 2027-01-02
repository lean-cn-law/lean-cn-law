## 《领事特权与豁免条例》第二十六条：对等原则

《中华人民共和国领事特权与豁免条例》（cn_02_019，1990-10-30 通过并施行）第二十六条规定外国给予中国相应人员领事特权豁免不同于中国给予该国相应人员时，中国政府根据对等原则可以给予相应领事特权与豁免。

模块 `CnLaw.Semantics.Constitutional.ConsularPrivileges.Reciprocity`，命名空间 `CnLaw.Semantics.Constitutional.ConsularPrivileges.Reciprocity`。与既有 `ConsularPrivileges` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第26条（对等原则） | 外国给予中国相应人员特权豁免不同于中国给予该国人员 ∧ 中国政府根据对等原则给予相应特权豁免 → 第26条要求成立。 | `art26_reciprocity_iff`, `art26_reciprocity_negated_iff`, `art26_reciprocity_edges` |

**未纳入本模块。** 特权豁免差异比较、对等原则及相应给予的具体认定，均由外部事实或有权解释核定；“可以给予”为裁量性规范，由输入事实标明是否给予。

**适用说明。** 第26条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.Reciprocity`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/Reciprocity.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_019/articles/第026条.md`；全国覆盖登记见 [`data/semantic_coverage/consular-privileges-reciprocity.json`](../../../data/semantic_coverage/consular-privileges-reciprocity.json)。
