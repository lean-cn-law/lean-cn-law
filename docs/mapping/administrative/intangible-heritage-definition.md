## 《非物质文化遗产法》第二条：非物质文化遗产的定义与文物保护法衔接

《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）第二条分款规定非物质文化遗产的定义、列举范围及组成实物和场所适用文物保护法的衔接。

模块 `CnLaw.Semantics.Administrative.IntangibleHeritage.Definition`，命名空间 `CnLaw.Semantics.Administrative.IntangibleHeritage.Definition`。与既有 `IntangibleHeritage` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第2条第1款（定义与列举） | 世代相传 ∧ 视为文化遗产组成部分 ∧ 传统文化表现形式或相关实物和场所 ∧ 属于第(一)至(六)项列举范围 → 定义要求成立。 | `art2_intangible_heritage_definition_iff`, `art2_intangible_heritage_definition_negated_iff`, `art2_intangible_heritage_definition_edges` |
| 第2条第2款（文物保护法衔接） | 属于非遗组成部分的实物和场所 ∧ 凡属文物 ∧ 适用文物保护法有关规定 → 第2款要求成立。 | `art2_cultural_relics_law_iff`, `art2_cultural_relics_law_negated_iff`, `art2_cultural_relics_law_edges` |

**未纳入本模块。** 世代相传、文化遗产组成、表现形式或载体、列举范围及文物属性的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模，第1款引文含完整列举项。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.Definition`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/Definition.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_056/articles/第002条.md`；全国覆盖登记见 [`data/semantic_coverage/intangible-heritage-definition.json`](../../../data/semantic_coverage/intangible-heritage-definition.json)。
