## 《专利法》第四十七条：专利权无效宣告的溯及力与返还

《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）第四十七条分三款规定：宣告无效的专利权视为自始即不存在；无效宣告决定对已执行判决调解书、已履行处理决定及已履行许可转让合同不具有追溯力，但恶意造成损失应赔偿；不返还赔偿金、使用费、转让费明显违反公平原则的应全部或部分返还。

模块 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentInvalidationRetroactivity`，命名空间 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentInvalidationRetroactivity`。与既有 `PatentInvalidation`、`PatentInvalidationProcedure` 等模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第47条第1款 | 专利权被宣告无效时，视为自始即不存在；未宣告无效视为未触发。 | `art47_paragraph1_iff`, `art47_paragraph1_negated_iff`, `art47_paragraph1_edges` |
| 第47条第2款前段 | 对已执行判决调解书 ∧ 已履行处理决定 ∧ 已履行许可转让合同 均不具有追溯力 → 前段要求成立。 | `art47_paragraph2_no_retroactivity_iff`, `art47_paragraph2_no_retroactivity_negated_iff`, `art47_paragraph2_no_retroactivity_edges` |
| 第47条第2款但书 | 专利权人恶意造成损失时，应给予赔偿；无恶意损失视为未触发。 | `art47_paragraph2_bad_faith_iff`, `art47_paragraph2_bad_faith_negated_iff`, `art47_paragraph2_bad_faith_edges` |
| 第47条第3款 | 不返还赔偿金、使用费、转让费明显违反公平原则时，应全部或部分返还；不违反视为未触发。 | `art47_paragraph3_iff`, `art47_paragraph3_negated_iff`, `art47_paragraph3_edges` |

**未纳入本模块。** 宣告无效、恶意、损失、公平原则及返还范围的认定，由外部事实或有权解释核定。

**适用说明。** 第1、2款但书及第3款为条件规范 `condition.not.or consequence`，第2款前段为强克莱尼合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentInvalidationRetroactivity`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentInvalidationRetroactivity.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_003/articles/第047条.md`；全国覆盖登记见 [`data/semantic_coverage/patent-invalidation-retroactivity.json`](../../../data/semantic_coverage/patent-invalidation-retroactivity.json)。
