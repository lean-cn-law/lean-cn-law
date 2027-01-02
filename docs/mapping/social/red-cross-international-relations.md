## 《红十字会法》第六条：对外友好合作关系

《中华人民共和国红十字会法》（cn_06_009，2017-02-24 修订，2017-05-08 施行）第六条：中国红十字会根据独立、平等、互相尊重的原则，发展同各国红十字会和红新月会的友好合作关系。

模块 `CnLaw.Semantics.Social.RedCrossSociety.InternationalRelations`，命名空间 `CnLaw.Semantics.Social.RedCrossSociety.InternationalRelations`。与既有 `RedCrossSociety` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第6条（对外合作） | 根据独立、平等、互相尊重原则 ∧ 发展同各国红十字会和红新月会的友好合作关系 → 第6条要求成立。 | `art6_international_relations_iff`, `art6_international_relations_negated_iff`, `art6_international_relations_edges` |

**未纳入本模块。** 原则及友好合作关系发展的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第6条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Social.RedCrossSociety.InternationalRelations`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/InternationalRelations.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_06_009/articles/第006条.md`；全国覆盖登记见 [`data/semantic_coverage/red-cross-international-relations.json`](../../../data/semantic_coverage/red-cross-international-relations.json)。
