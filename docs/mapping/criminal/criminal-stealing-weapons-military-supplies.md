## 《刑法》第四百三十八条：盗窃、抢夺武器装备、军用物资罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百三十八条（两款）：第1款盗窃、抢夺武器装备或者军用物资的，处五年以下有期徒刑或者拘役；情节严重的，处五年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑、无期徒刑或者死刑。第2款盗窃、抢夺枪支、弹药、爆炸物的，依照本法第一百二十七条的规定处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.StealingWeaponsMilitarySuppliesCrime` · 命名空间 `CnLaw.Semantics.CriminalStealingWeaponsMilitarySupplies`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第438条第1款（构成要件） | 盗窃、抢夺武器装备 ∨ 盗窃、抢夺军用物资 → 构成要件成立。 | `art438_elements_iff`, `art438_elements_negated_iff`, `art438_elements_edges` |
| 第438条第1款（加重档次） | 构成要件成立 ∧ 情节严重 ∧ 情节特别严重未成立 → 情节严重档（五年以上十年以下有期徒刑）；构成要件成立 ∧ 情节严重 ∧ 情节特别严重 → 情节特别严重档（十年以上有期徒刑、无期徒刑或者死刑）；两档互斥。 | `art438_serious_tiers_iff`, `art438_serious_tiers_negated_iff`, `art438_serious_tiers_exclusive`, `art438_serious_tiers_edges` |
| 第438条第1款基本档有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art438_basic_fixed_term_bounds_iff`, `art438_basic_fixed_term_bounds_negated_iff`, `art438_basic_fixed_term_bounds_edges` |
| 第438条第1款情节严重档有期徒刑幅度 | 五年以上十年以下为 60 至 120 个月（第99条“以上、以下”包括本数）。 | `art438_serious_fixed_term_bounds_iff`, `art438_serious_fixed_term_bounds_negated_iff`, `art438_serious_fixed_term_bounds_edges` |
| 第438条第1款情节特别严重档有期徒刑幅度 | 十年以上有期徒刑依第45条上限十五年为 120 至 180 个月（第99条“以上”包括本数）；无期徒刑、死刑不在本模型。 | `art438_especially_serious_fixed_term_bounds_iff`, `art438_especially_serious_fixed_term_bounds_negated_iff`, `art438_especially_serious_fixed_term_bounds_edges` |

**未纳入本模块。** 第2款“盗窃、抢夺枪支、弹药、爆炸物的，依照本法第一百二十七条的规定处罚”为转致条款，不在本模块建模；“武器装备”“军用物资”“盗窃、抢夺”“情节严重”“情节特别严重”的认定，拘役、无期徒刑与死刑，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第438条第1款构成要件为两种对象行为择一；法定刑分基本档、情节严重档与情节特别严重档；加重档次模型以“情节严重 ∧ 情节特别严重未成立”为情节严重档、“情节严重 ∧ 情节特别严重”为情节特别严重档（两档互斥，模型假设情节特别严重以情节严重为前提）；有期徒刑月数依第45条与第99条核定（6–60、60–120、120–180）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.StealingWeaponsMilitarySuppliesCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/StealingWeaponsMilitarySuppliesCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第438条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-stealing-weapons-military-supplies.json`](../../../data/semantic_coverage/criminal-stealing-weapons-military-supplies.json)。
