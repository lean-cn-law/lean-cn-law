## 《刑法》第三百二十九条：抢夺、窃取国有档案罪；擅自出卖、转让国有档案罪；从一重处罚规则

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百二十九条第一款：抢夺、窃取国家所有的档案的，处五年以下有期徒刑或者拘役。第二款：违反档案法的规定，擅自出卖、转让国家所有的档案，情节严重的，处三年以下有期徒刑或者拘役。第三款：有前两款行为，同时又构成本法规定的其他犯罪的，依照处罚较重的规定定罪处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.SeizingAndSellingArchivesCrimes` · 命名空间 `CnLaw.Semantics.CriminalSeizingAndSellingArchives`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第三百二十九条第1款（构成要件） | 抢夺国家所有的档案 ∨ 窃取国家所有的档案 → 抢夺、窃取国有档案罪构成要件成立；两项行为均不成立的不成立。 | `art329_1_elements_iff`, `art329_1_elements_negated_iff`, `art329_1_elements_edges` |
| 第1款有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art329_1_fixed_term_bounds_iff`, `art329_1_fixed_term_bounds_negated_iff`, `art329_1_fixed_term_bounds_edges` |
| 第三百二十九条第2款（构成要件） | 违反档案法的规定 ∧（擅自出卖国家所有的档案 ∨ 擅自转让国家所有的档案）∧ 情节严重 → 擅自出卖、转让国有档案罪构成要件成立；任一要件不成立的不成立。 | `art329_2_elements_iff`, `art329_2_elements_negated_iff`, `art329_2_elements_edges` |
| 第2款有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art329_2_fixed_term_bounds_iff`, `art329_2_fixed_term_bounds_negated_iff`, `art329_2_fixed_term_bounds_edges` |
| 第三百二十九条第3款（从一重处罚规则） | （有第1款行为 ∨ 有第2款行为）∧ 同时又构成本法规定的其他犯罪 → 依照处罚较重的规定定罪处罚。 | `art329_3_heavier_punishment_rule_iff`, `art329_3_heavier_punishment_rule_negated_iff`, `art329_3_heavier_punishment_rule_edges` |

**未纳入本模块。** “国家所有的档案”“抢夺”“窃取”“违反档案法的规定”“擅自出卖”“擅自转让”“情节严重”“本法规定的其他犯罪”“处罚较重”的认定，拘役、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第329条第1款构成要件为“抢夺国家所有的档案 ∨ 窃取国家所有的档案”，有期徒刑幅度 6–60 个月；第2款构成要件为“违反档案法的规定 ∧（擅自出卖国家所有的档案 ∨ 擅自转让国家所有的档案）∧ 情节严重”，有期徒刑幅度 6–36 个月；第3款为“（有第1款行为 ∨ 有第2款行为）∧ 同时又构成本法规定的其他犯罪 → 依照处罚较重的规定定罪处罚”；有期徒刑月数依第45条与第99条核定。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SeizingAndSellingArchivesCrimes`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SeizingAndSellingArchivesCrimes.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第329条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-seizing-and-selling-archives.json`](../../../data/semantic_coverage/criminal-seizing-and-selling-archives.json)。
