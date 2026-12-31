## 《刑法》第三百二十条：提供伪造、变造的出入境证件罪、出售出入境证件罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百二十条：为他人提供伪造、变造的护照、签证等出入境证件，或者出售护照、签证等出入境证件的，处五年以下有期徒刑，并处罚金；情节严重的，处五年以上有期徒刑，并处罚金。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.EntryExitDocumentOffenses` · 命名空间 `CnLaw.Semantics.CriminalEntryExitDocumentOffenses`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第320条（构成要件） | 为他人提供伪造、变造的护照、签证等出入境证件 ∨ 出售护照、签证等出入境证件 → 构成要件成立；两种行为均不成立的方不成立。 | `art320_elements_iff`, `art320_elements_negated_iff`, `art320_elements_edges` |
| 第320条（两档法定刑） | 构成要件成立 ∧ 不属情节严重 → 基本档（五年以下有期徒刑，并处罚金）；构成要件成立 ∧ 情节严重 → 情节严重档（五年以上有期徒刑，并处罚金）；两档互斥。 | `art320_penalty_tiers_iff`, `art320_penalty_tiers_negated_iff`, `art320_penalty_tiers_exclusive`, `art320_penalty_tiers_edges` |
| 第320条基本档有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；罚金不在本模型。 | `art320_basic_fixed_term_bounds_iff`, `art320_basic_fixed_term_bounds_negated_iff`, `art320_basic_fixed_term_bounds_edges` |
| 第320条情节严重档有期徒刑幅度 | 五年以上有期徒刑依第45条上限十五年为 60 至 180 个月（第99条“以上”包括本数）；罚金不在本模型。 | `art320_aggravated_fixed_term_bounds_iff`, `art320_aggravated_fixed_term_bounds_negated_iff`, `art320_aggravated_fixed_term_bounds_edges` |

**未纳入本模块。** “伪造、变造”“出入境证件”“为他人提供”“出售”“情节严重”的认定与罚金数额，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第320条构成要件为二行为择一；法定刑分基本档与情节严重档（两档互斥），本条无拘役、管制；有期徒刑月数依第45条与第99条核定（6–60、60–180）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EntryExitDocumentOffenses`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/EntryExitDocumentOffenses.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第320条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-entry-exit-document-offenses.json`](../../../data/semantic_coverage/criminal-entry-exit-document-offenses.json)。
