## 《非物质文化遗产法》第四十四条：知识产权与其他法律行政法规的衔接

《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）第四十四条分两款规定使用非遗涉及知识产权适用有关法律行政法规，以及传统医药、传统工艺美术等保护适用其他法律行政法规的特别规定。

模块 `CnLaw.Semantics.Administrative.IntangibleHeritage.IntellectualPropertyAndOtherLaws`，命名空间 `CnLaw.Semantics.Administrative.IntangibleHeritage.IntellectualPropertyAndOtherLaws`。与既有 `IntangibleHeritage` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第44条第1款（知识产权衔接） | 使用非物质文化遗产涉及知识产权 ∧ 适用有关法律、行政法规规定 → 第1款要求成立。 | `art44_intellectual_property_interface_iff`, `art44_intellectual_property_interface_negated_iff`, `art44_intellectual_property_interface_edges` |
| 第44条第2款（其他法律行政法规衔接） | 传统医药、传统工艺美术等保护 ∧ 其他法律、行政法规另有规定 ∧ 依照其规定 → 第2款要求成立。 | `art44_traditional_medicine_interface_iff`, `art44_traditional_medicine_interface_negated_iff`, `art44_traditional_medicine_interface_edges` |

**未纳入本模块。** 知识产权涉及、有关法律行政法规适用、传统医药工艺美术保护及其他规定内容的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.IntellectualPropertyAndOtherLaws`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/IntellectualPropertyAndOtherLaws.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_056/articles/第044条.md`；全国覆盖登记见 [`data/semantic_coverage/intangible-heritage-ip-other-laws.json`](../../../data/semantic_coverage/intangible-heritage-ip-other-laws.json)。
