## 《刑法》第四百三十条：军人叛逃罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百三十条（两款）：第1款在履行公务期间，擅离岗位，叛逃境外或者在境外叛逃，危害国家军事利益的，处五年以下有期徒刑或者拘役；情节严重的，处五年以上有期徒刑。第2款驾驶航空器、舰船叛逃的，或者有其他特别严重情节的，处十年以上有期徒刑、无期徒刑或者死刑。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.MilitaryDefectionCrime` · 命名空间 `CnLaw.Semantics.CriminalMilitaryDefection`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第430条第1款（构成要件） | 在履行公务期间擅离岗位 ∧ （叛逃境外 ∨ 在境外叛逃） ∧ 危害国家军事利益 → 构成要件成立。 | `art430_para1_elements_iff`, `art430_para1_elements_negated_iff`, `art430_para1_elements_edges` |
| 第430条第1款（两档法定刑） | 构成要件成立 ∧ 不属情节严重 → 基本档（五年以下有期徒刑或者拘役）；构成要件成立 ∧ 情节严重 → 情节严重档（五年以上有期徒刑）；两档互斥。 | `art430_penalty_tiers_iff`, `art430_penalty_tiers_negated_iff`, `art430_penalty_tiers_exclusive`, `art430_penalty_tiers_edges` |
| 第430条第1款基本档有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art430_basic_fixed_term_bounds_iff`, `art430_basic_fixed_term_bounds_negated_iff`, `art430_basic_fixed_term_bounds_edges` |
| 第430条第1款情节严重档有期徒刑幅度 | 五年以上有期徒刑依第45条上限十五年为 60 至 180 个月（第99条“以上”包括本数）。 | `art430_aggravated_fixed_term_bounds_iff`, `art430_aggravated_fixed_term_bounds_negated_iff`, `art430_aggravated_fixed_term_bounds_edges` |
| 第430条第2款（构成要件） | 驾驶航空器、舰船叛逃 ∨ 有其他特别严重情节 → 第2款情形成立。 | `art430_para2_elements_iff`, `art430_para2_elements_negated_iff`, `art430_para2_elements_edges` |
| 第430条第2款有期徒刑幅度 | 十年以上有期徒刑依第45条上限十五年为 120 至 180 个月（第99条“以上”包括本数）；无期徒刑、死刑不在本模型。 | `art430_para2_fixed_term_bounds_iff`, `art430_para2_fixed_term_bounds_negated_iff`, `art430_para2_fixed_term_bounds_edges` |

**未纳入本模块。** “履行公务期间”“擅离岗位”“叛逃境外”“在境外叛逃”“危害国家军事利益”“情节严重”“驾驶航空器、舰船叛逃”“其他特别严重情节”的认定，拘役、无期徒刑与死刑，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第430条两款分别建模：第1款构成要件为“擅离岗位 ∧ （叛逃境外 ∨ 在境外叛逃） ∧ 危害国家军事利益”，法定刑分基本档与情节严重档（两档互斥）；第2款情形要件为“驾驶航空器、舰船叛逃 ∨ 其他特别严重情节”，有期徒刑部分为十年以上（120–180 个月）。有期徒刑月数依第45条与第99条核定（6–60、60–180、120–180）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.MilitaryDefectionCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/MilitaryDefectionCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第430条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-military-defection.json`](../../../data/semantic_coverage/criminal-military-defection.json)。
