## 《非物质文化遗产法》第三十六条：展示场所和传承场所的设立与使用

《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）第三十六条：国家鼓励和支持公民、法人和其他组织依法设立非物质文化遗产展示场所和传承场所，展示和传承非物质文化遗产代表性项目。

模块 `CnLaw.Semantics.Administrative.IntangibleHeritage.ExhibitionAndInheritanceVenues`，命名空间 `CnLaw.Semantics.Administrative.IntangibleHeritage.ExhibitionAndInheritanceVenues`。与既有 `IntangibleHeritage` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第36条（场所设立与使用） | 国家鼓励和支持依法设立展示场所和传承场所 ∧ 展示和传承代表性项目 → 第36条要求成立。 | `art36_exhibition_and_inheritance_venues_iff`, `art36_exhibition_and_inheritance_venues_negated_iff`, `art36_exhibition_and_inheritance_venues_edges` |

**未纳入本模块。** 场所设立、鼓励支持与展示传承行为的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第36条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.ExhibitionAndInheritanceVenues`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/ExhibitionAndInheritanceVenues.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_056/articles/第036条.md`；全国覆盖登记见 [`data/semantic_coverage/intangible-heritage-exhibition-venues.json`](../../../data/semantic_coverage/intangible-heritage-exhibition-venues.json)。
