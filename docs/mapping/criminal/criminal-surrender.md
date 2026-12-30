## 《刑法》第四百二十三条：投降罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百二十三条：第一款，在战场上贪生怕死，自动放下武器投降敌人的，处三年以上十年以下有期徒刑；情节严重的，处十年以上有期徒刑或者无期徒刑。第二款，投降后为敌人效劳的，处十年以上有期徒刑、无期徒刑或者死刑。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.SurrenderCrime` · 命名空间 `CnLaw.Semantics.CriminalSurrender`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第423条第一款（构成要件） | 在战场上贪生怕死 ∧ 自动放下武器投降敌人 → 构成要件成立。 | `art423_elements_iff`, `art423_elements_negated_iff`, `art423_elements_edges` |
| 第423条第一款（两档法定刑） | 构成要件成立 ∧ 情节未达严重 → 基本档（三年以上十年以下有期徒刑）；构成要件成立 ∧ 情节严重 → 加重档（十年以上有期徒刑或者无期徒刑）；两档互斥。 | `art423_penalty_tiers_iff`, `art423_penalty_tiers_negated_iff`, `art423_penalty_tiers_exclusive`, `art423_penalty_tiers_edges` |
| 第423条第一款基本档有期徒刑幅度 | 三年以上十年以下为 36 至 120 个月（第99条“以上、以下”包括本数）。 | `art423_basic_fixed_term_bounds_iff`, `art423_basic_fixed_term_bounds_negated_iff`, `art423_basic_fixed_term_bounds_edges` |
| 第423条第一款加重档有期徒刑幅度 | 十年以上有期徒刑依第45条上限十五年为 120 至 180 个月（第99条“以上”包括本数）；无期徒刑不在本模型。 | `art423_aggravated_fixed_term_bounds_iff`, `art423_aggravated_fixed_term_bounds_negated_iff`, `art423_aggravated_fixed_term_bounds_edges` |
| 第423条第二款（构成要件） | 投降 ∧ 投降后为敌人效劳 → 构成要件成立。 | `art423_serving_enemy_elements_iff`, `art423_serving_enemy_elements_negated_iff`, `art423_serving_enemy_elements_edges` |
| 第423条第二款有期徒刑幅度 | 十年以上有期徒刑依第45条上限十五年为 120 至 180 个月（第99条“以上”包括本数）；无期徒刑、死刑不在本模型。 | `art423_serving_enemy_fixed_term_bounds_iff`, `art423_serving_enemy_fixed_term_bounds_negated_iff`, `art423_serving_enemy_fixed_term_bounds_edges` |

**未纳入本模块。** “战场”“贪生怕死”“自动放下武器投降敌人”“情节严重”“为敌人效劳”的认定，无期徒刑、死刑，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第423条第一款构成要件为“在战场上贪生怕死 ∧ 自动放下武器投降敌人”，法定刑分基本档与情节严重档（两档互斥）；第二款构成要件为“投降 ∧ 为敌人效劳”，法定刑为十年以上有期徒刑、无期徒刑或者死刑（模型只核十年以上有期徒刑 120–180 个月）；有期徒刑月数依第45条与第99条核定（36–120、120–180）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SurrenderCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SurrenderCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第423条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-surrender.json`](../../../data/semantic_coverage/criminal-surrender.json)。
