## 《红十字会法》第十八条：对红十字会公益事业的扶持

《中华人民共和国红十字会法》（cn_06_009，2017-02-24 修订，2017-05-08 施行）第十八条：国家对红十字会兴办的与其宗旨相符的公益事业给予扶持。

模块 `CnLaw.Semantics.Social.RedCrossSociety.PublicWelfareSupport`，命名空间 `CnLaw.Semantics.Social.RedCrossSociety.PublicWelfareSupport`。与既有 `RedCrossSociety` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第18条（公益事业扶持） | 红十字会兴办与其宗旨相符的公益事业 ∧ 国家给予扶持 → 第18条要求成立。 | `art18_public_welfare_support_iff`, `art18_public_welfare_support_negated_iff`, `art18_public_welfare_support_edges` |

**未纳入本模块。** 公益事业、宗旨相符性及国家扶持的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第18条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Social.RedCrossSociety.PublicWelfareSupport`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/PublicWelfareSupport.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_06_009/articles/第018条.md`；全国覆盖登记见 [`data/semantic_coverage/red-cross-public-welfare-support.json`](../../../data/semantic_coverage/red-cross-public-welfare-support.json)。
