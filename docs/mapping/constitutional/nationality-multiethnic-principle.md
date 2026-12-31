## 《国籍法》第二条：统一多民族国家与各民族人民国籍

《中华人民共和国国籍法》（cn_02_005，1980-09-10 公布施行）第二条：中华人民共和国是统一的多民族的国家，各民族的人都具有中国国籍。

模块 `CnLaw.Semantics.Constitutional.PublicOffice.NationalityMultiEthnicPrinciple`，命名空间 `CnLaw.Semantics.Constitutional.PublicOffice.NationalityMultiEthnicPrinciple`。与既有 `Nationality` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第2条（多民族原则） | 中华人民共和国是统一的多民族国家 ∧ 各民族的人都具有中国国籍 → 第2条要求成立。 | `art2_multiethnic_principle_iff`, `art2_multiethnic_principle_negated_iff`, `art2_multiethnic_principle_edges` |

**未纳入本模块。** 国家结构与各民族人民国籍的具体认定，均由外部规范或事实核定。

**适用说明。** 第2条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityMultiEthnicPrinciple`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.PublicOffice.NationalityMultiEthnicPrinciple.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_005/articles/第002条.md`；全国覆盖登记见 [`data/semantic_coverage/nationality-multiethnic-principle.json`](../../../data/semantic_coverage/nationality-multiethnic-principle.json)。
