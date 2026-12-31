## 《刑法》第四百三十二条：故意或者过失泄露军事秘密罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百三十二条：违反保守国家秘密法规，故意或者过失泄露军事秘密，情节严重的，处五年以下有期徒刑或者拘役；情节特别严重的，处五年以上十年以下有期徒刑。战时犯前款罪的，处五年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑或者无期徒刑。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.MilitarySecretsDisclosureCrime` · 命名空间 `CnLaw.Semantics.CriminalMilitarySecretsDisclosure`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第432条第一款（构成要件） | 违反保守国家秘密法规 ∧ 故意或者过失泄露军事秘密 ∧ 情节严重 → 构成要件成立。 | `art432_elements_iff`, `art432_elements_negated_iff`, `art432_elements_edges` |
| 第432条第一款（两档法定刑） | 构成要件成立 ∧ 情节未达特别严重 → 基本档；构成要件成立 ∧ 情节特别严重 → 加重档；两档互斥。 | `art432_peace_penalty_tiers_iff`, `art432_peace_penalty_tiers_negated_iff`, `art432_peace_penalty_tiers_exclusive`, `art432_peace_penalty_tiers_edges` |
| 第432条第一款基本档有期徒刑幅度 | 五年以下 = 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art432_peace_basic_fixed_term_bounds_iff`, `art432_peace_basic_fixed_term_bounds_negated_iff`, `art432_peace_basic_fixed_term_bounds_edges` |
| 第432条第一款加重档有期徒刑幅度 | 五年以上十年以下 = 60 至 120 个月。 | `art432_peace_aggravated_fixed_term_bounds_iff`, `art432_peace_aggravated_fixed_term_bounds_negated_iff`, `art432_peace_aggravated_fixed_term_bounds_edges` |
| 第432条第二款（战时两档法定刑） | 战时犯前款罪 ∧ 情节未达特别严重 → 五年以上十年以下有期徒刑；战时犯前款罪 ∧ 情节特别严重 → 十年以上有期徒刑或者无期徒刑；两档互斥。 | `art432_wartime_penalty_tiers_iff`, `art432_wartime_penalty_tiers_negated_iff`, `art432_wartime_penalty_tiers_exclusive`, `art432_wartime_penalty_tiers_edges` |
| 第432条第二款战时基本档有期徒刑幅度 | 60 至 120 个月。 | `art432_wartime_basic_fixed_term_bounds_iff`, `art432_wartime_basic_fixed_term_bounds_negated_iff`, `art432_wartime_basic_fixed_term_bounds_edges` |
| 第432条第二款战时特别严重档有期徒刑幅度 | 十年以上有期徒刑 = 120 至 180 个月（第45条十五年上限）；无期徒刑不在本模型。 | `art432_wartime_aggravated_fixed_term_bounds_iff`, `art432_wartime_aggravated_fixed_term_bounds_negated_iff`, `art432_wartime_aggravated_fixed_term_bounds_edges` |

**未纳入本模块。** “违反保守国家秘密法规”“故意或者过失泄露军事秘密”“军事秘密”“情节严重”“情节特别严重”“战时”的认定，拘役、无期徒刑，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第432条第一款构成要件为三要件合取；第一、二款各分两档（基本档与情节特别严重档互斥，按条文文义将“特别严重”作为独立档次）；有期徒刑月数依第45条与第99条核定（6–60、60–120、120–180）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.MilitarySecretsDisclosureCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/MilitarySecretsDisclosureCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第432条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-military-secrets-disclosure.json`](../../../data/semantic_coverage/criminal-military-secrets-disclosure.json)。
