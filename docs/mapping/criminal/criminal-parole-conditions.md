## 《刑法》第八十一条：假释的条件与禁止

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第八十一条：被判处有期徒刑的犯罪分子，执行原判刑期二分之一以上，被判处无期徒刑的犯罪分子，实际执行十三年以上，如果认真遵守监规，接受教育改造，确有悔改表现，没有再犯罪的危险的，可以假释。如果有特殊情况，经最高人民法院核准，可以不受上述执行刑期的限制。对累犯以及因故意杀人、强奸、抢劫、绑架、放火、爆炸、投放危险物质或者有组织的暴力性犯罪被判处十年以上有期徒刑、无期徒刑的犯罪分子，不得假释。对犯罪分子决定假释时，应当考虑其假释后对所居住社区的影响。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ParoleConditionsCrime` · 命名空间 `CnLaw.Semantics.CriminalParoleConditions`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第81条第一款（有期徒刑执行刑期阈值） | 执行原判刑期二分之一以上 ↔ 2 × 已执行刑期 ≥ 原判刑期（月数）。 | `art81_fixed_term_execution_threshold_iff`, `art81_fixed_term_execution_threshold_negated_iff`, `art81_fixed_term_execution_threshold_edges` |
| 第81条第一款（无期徒刑执行刑期阈值） | 实际执行十三年以上 ↔ 实际执行月数 ≥ 156（13 × 12）。 | `art81_life_execution_threshold_iff`, `art81_life_execution_threshold_negated_iff`, `art81_life_execution_threshold_edges` |
| 第81条第二款（不得假释） | 累犯 ∨ 因故意杀人、强奸、抢劫、绑架、放火、爆炸、投放危险物质或者有组织的暴力性犯罪被判处十年以上有期徒刑、无期徒刑 → 不得假释。 | `art81_parole_exclusion_iff`, `art81_parole_exclusion_negated_iff`, `art81_parole_exclusion_edges` |

**未纳入本模块。** “认真遵守监规，接受教育改造，确有悔改表现，没有再犯罪的危险”、特殊情况经最高人民法院核准、假释后对所居住社区的影响，“累犯”“所列暴力性犯罪被判处十年以上有期徒刑、无期徒刑”的认定，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第81条第一款两个执行刑期阈值以月数数值化（2 × 已执行 ≥ 原判刑期；≥ 156 个月）；第二款不得假释排除为 or 要件。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ParoleConditionsCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ParoleConditionsCrime.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第081条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-parole-conditions.json`](../../../data/semantic_coverage/criminal-parole-conditions.json)。
