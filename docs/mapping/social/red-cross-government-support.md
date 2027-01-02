## 《红十字会法》第五条：各级人民政府的支持、保障与监督

《中华人民共和国红十字会法》（cn_06_009，2017-02-24 修订，2017-05-08 施行）第五条：各级人民政府对红十字会给予支持和资助，保障红十字会依法履行职责，并对其活动进行监督。

模块 `CnLaw.Semantics.Social.RedCrossSociety.GovernmentSupportAndSupervision`，命名空间 `CnLaw.Semantics.Social.RedCrossSociety.GovernmentSupportAndSupervision`。与既有 `RedCrossSociety` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第5条（支持保障与监督） | 各级人民政府给予支持和资助 ∧ 保障红十字会依法履行职责 ∧ 对其活动进行监督 → 第5条要求成立。 | `art5_government_support_and_supervision_iff`, `art5_government_support_and_supervision_negated_iff`, `art5_government_support_and_supervision_edges` |

**未纳入本模块。** 支持资助、职责保障与活动监督的具体履行及认定，均由外部事实或有权解释核定。

**适用说明。** 第5条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Social.RedCrossSociety.GovernmentSupportAndSupervision`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/GovernmentSupportAndSupervision.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_06_009/articles/第005条.md`；全国覆盖登记见 [`data/semantic_coverage/red-cross-government-support.json`](../../../data/semantic_coverage/red-cross-government-support.json)。
