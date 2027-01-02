## 《刑法》第三百六十七条：淫秽物品的定义与排除

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百六十七条：本法所称淫秽物品，是指具体描绘性行为或者露骨宣扬色情的诲淫性的书刊、影片、录像带、录音带、图片及其他淫秽物品。有关人体生理、医学知识的科学著作不是淫秽物品。包含有色情内容的有艺术价值的文学、艺术作品不视为淫秽物品。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.PornographyDefinitionCrime` · 命名空间 `CnLaw.Semantics.CriminalPornographyDefinition`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第367条第一款（定义） | 具体描绘性行为或者露骨宣扬色情 ∧ 诲淫性的书刊、影片、录像带、录音带、图片及其他淫秽物品 → 属于淫秽物品。 | `art367_paragraph_one_definition_iff`, `art367_paragraph_one_definition_negated_iff`, `art367_paragraph_one_definition_edges` |
| 第367条第二款（科学著作排除） | 有关人体生理、医学知识 ∧ 科学著作 → 不是淫秽物品。 | `art367_paragraph_two_exemption_iff`, `art367_paragraph_two_exemption_negated_iff`, `art367_paragraph_two_exemption_edges` |
| 第367条第三款（艺术作品排除） | 文学、艺术作品 ∧ 有艺术价值 ∧ 包含有色情内容 → 不视为淫秽物品。 | `art367_paragraph_three_exemption_iff`, `art367_paragraph_three_exemption_negated_iff`, `art367_paragraph_three_exemption_edges` |

**未纳入本模块。** “具体描绘性行为或者露骨宣扬色情”“诲淫性的书刊、影片、录像带、录音带、图片及其他淫秽物品”“有关人体生理、医学知识的科学著作”“有艺术价值的文学、艺术作品”的认定，第363条至第366条各罪的构成要件与量刑，均由外部规范或事实核定。

**适用说明。** 第367条第一款定义要件为二要件合取；第二款、第三款排除要件分别为二要件、三要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PornographyDefinitionCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PornographyDefinitionCrime.lean --check-downstream`（生成 22 个候选：22 有效、0 无效；拦截 22/22，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第367条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-pornography-definition.json`](../../../data/semantic_coverage/criminal-pornography-definition.json)。
