## 《非物质文化遗产法》第三条：保存与保护措施

《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）第三条规定国家对非物质文化遗产采取认定、记录、建档等措施予以保存，对体现中华民族优秀传统文化且有历史、文学、艺术、科学价值的非遗采取传承、传播等措施予以保护。

模块 `CnLaw.Semantics.Administrative.IntangibleHeritage.PreservationAndProtectionMeasures`，命名空间 `CnLaw.Semantics.Administrative.IntangibleHeritage.PreservationAndProtectionMeasures`。与既有 `IntangibleHeritage` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第3条保存要求 | 国家采取认定、记录、建档等措施 ∧ 予以保存 → 保存要求成立。 | `art3_preservation_measures_iff`, `art3_preservation_measures_negated_iff`, `art3_preservation_measures_edges` |
| 第3条保护要求 | 体现中华民族优秀传统文化 ∧ 具有历史、文学、艺术、科学价值 ∧ 采取传承、传播等措施予以保护 → 保护要求成立。 | `art3_protection_measures_iff`, `art3_protection_measures_negated_iff`, `art3_protection_measures_edges` |

**未纳入本模块。** 各项价值、措施与保存保护行为的认定，均由外部事实或有权解释核定。

**适用说明。** 分句建模，共用第3条完整引文。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.PreservationAndProtectionMeasures`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/PreservationAndProtectionMeasures.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_056/articles/第003条.md`；全国覆盖登记见 [`data/semantic_coverage/intangible-heritage-preservation-protection.json`](../../../data/semantic_coverage/intangible-heritage-preservation-protection.json)。
