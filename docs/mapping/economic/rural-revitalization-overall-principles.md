## 《乡村振兴促进法》第四条：全面实施乡村振兴战略的指导思想与五项原则

《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）第四条：全面实施乡村振兴战略，应当坚持中国共产党的领导，贯彻创新、协调、绿色、开放、共享的新发展理念，走中国特色社会主义乡村振兴道路，促进共同富裕，遵循以下原则：（一）坚持农业农村优先发展；（二）坚持农民主体地位；（三）坚持人与自然和谐共生；（四）坚持改革创新；（五）坚持因地制宜、规划先行、循序渐进。

模块 `CnLaw.Semantics.Economic.RuralRevitalization.OverallPrinciples`，命名空间 `CnLaw.Semantics.Economic.RuralRevitalization.OverallPrinciples`。与既有 `RuralRevitalization` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第4条（指导思想） | 坚持党的领导 ∧ 贯彻新发展理念 ∧ 走中国特色社会主义乡村振兴道路 ∧ 促进共同富裕 全部成立 → 第4条指导思想要求成立。 | `art4_preamble_iff`, `art4_preamble_negated_iff`, `art4_preamble_edges` |
| 第4条（五项原则） | 五项原则全部成立 → 第4条原则要求成立；任一项否定则否定。 | `art4_principles_iff`, `art4_principles_negated_iff`, `art4_principles_edges` |

**未纳入本模块。** 指导思想四项与五项原则的具体认定，均由外部事实或有权解释核定；条文中“优先考虑、优先满足、优先保障、优先安排”等具体要求不在本模块逐项建模。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.RuralRevitalization.OverallPrinciples`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/OverallPrinciples.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_060/articles/第004条.md`；全国覆盖登记见 [`data/semantic_coverage/rural-revitalization-overall-principles.json`](../../../data/semantic_coverage/rural-revitalization-overall-principles.json)。
