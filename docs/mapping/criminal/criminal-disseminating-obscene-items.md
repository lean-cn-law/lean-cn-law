## 《刑法》第三百六十四条：传播淫秽物品罪与组织播放淫秽音像制品罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百六十四条第一款：传播淫秽的书刊、影片、音像、图片或者其他淫秽物品，情节严重的，处二年以下有期徒刑、拘役或者管制。第二款：组织播放淫秽的电影、录像等音像制品的，处三年以下有期徒刑、拘役或者管制，并处罚金；情节严重的，处三年以上十年以下有期徒刑，并处罚金。第三款：制作、复制淫秽的电影、录像等音像制品组织播放的，依照第二款的规定从重处罚。第四款：向不满十八周岁的未成年人传播淫秽物品的，从重处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.DisseminatingObsceneItemsCrimes` · 命名空间 `CnLaw.Semantics.CriminalDisseminatingObsceneItems`。与同章其他条文不重复；第366条、第367条不在本模块。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第三百六十四条第1款（构成要件） | 传播淫秽物品 ∧ 情节严重 → 传播淫秽物品罪构成要件成立。 | `art364_1_elements_iff`, `art364_1_elements_negated_iff`, `art364_1_elements_edges` |
| 第1款有期徒刑幅度 | 二年以下为 6 至 24 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制不在本模型；第1款未规定罚金。 | `art364_1_fixed_term_bounds_iff`, `art364_1_fixed_term_bounds_negated_iff`, `art364_1_fixed_term_bounds_edges` |
| 第三百六十四条第2款（构成要件） | 组织播放淫秽的电影、录像等音像制品 → 组织播放淫秽音像制品罪构成要件成立。 | `art364_2_elements_iff`, `art364_2_elements_negated_iff`, `art364_2_elements_edges` |
| 第三百六十四条第2款（两档法定刑） | 构成要件成立 ∧ 情节严重否定 → 三年以下有期徒刑、拘役或者管制，并处罚金；构成要件成立 ∧ 情节严重 → 三年以上十年以下有期徒刑，并处罚金；两档互斥。 | `art364_2_penalty_tiers_iff`, `art364_2_penalty_tiers_negated_iff`, `art364_2_penalty_tiers_exclusive`, `art364_2_penalty_tiers_edges` |
| 第2款基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制与罚金不在本模型。 | `art364_2_basic_fixed_term_bounds_iff`, `art364_2_basic_fixed_term_bounds_negated_iff`, `art364_2_basic_fixed_term_bounds_edges` |
| 第2款情节严重档有期徒刑幅度 | 三年以上十年以下为 36 至 120 个月（第99条“以上”“以下”包括本数）；罚金不在本模型。 | `art364_2_aggravated_fixed_term_bounds_iff`, `art364_2_aggravated_fixed_term_bounds_negated_iff`, `art364_2_aggravated_fixed_term_bounds_edges` |
| 第三百六十四条第3款（从重规则） | 制作、复制淫秽的电影、录像等音像制品 ∧ 组织播放 → 依照第2款的规定从重处罚。 | `art364_3_production_playback_aggravation_iff`, `art364_3_production_playback_aggravation_negated_iff`, `art364_3_production_playback_aggravation_edges` |
| 第三百六十四条第4款（从重规则） | 向不满十八周岁的未成年人传播淫秽物品 → 从重处罚。 | `art364_4_minor_aggravation_rule_iff`, `art364_4_minor_aggravation_rule_negated_iff`, `art364_4_minor_aggravation_rule_edges` |

**未纳入本模块。** “传播”“淫秽物品”“情节严重”“组织播放”“淫秽的电影、录像等音像制品”“制作、复制”“不满十八周岁的未成年人”的认定，拘役、管制与罚金，从重处罚的具体幅度，自首立功与宣告刑裁量，以及第366条单位犯罪与第367条淫秽物品的定义，均由外部规范或事实核定。

**适用说明。** 第364条第1款构成要件为“传播淫秽物品 ∧ 情节严重”，法定刑为二年以下有期徒刑、拘役或者管制（6–24 个月）；第2款构成要件为“组织播放淫秽的电影、录像等音像制品”，两档法定刑为“三年以下有期徒刑、拘役或者管制，并处罚金”与“情节严重 → 三年以上十年以下有期徒刑，并处罚金”（6–36、36–120 个月）；第3款为“制作、复制淫秽的电影、录像等音像制品 ∧ 组织播放 → 依照第2款的规定从重处罚”；第4款为“向不满十八周岁的未成年人传播淫秽物品 → 从重处罚”；有期徒刑月数依第45条与第99条核定。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DisseminatingObsceneItemsCrimes`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DisseminatingObsceneItemsCrimes.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第364条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-disseminating-obscene-items.json`](../../../data/semantic_coverage/criminal-disseminating-obscene-items.json)。
