## 《刑法》第一百八十八条：违规出具金融票证罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百八十八条：银行或者其他金融机构的工作人员违反规定，为他人出具信用证或者其他保函、票据、存单、资信证明，情节严重的，处五年以下有期徒刑或者拘役；情节特别严重的，处五年以上有期徒刑。单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.IllegalFinancialInstrumentsIssuanceCrime` · 命名空间 `CnLaw.Semantics.CriminalIllegalFinancialInstruments`。与同节其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百八十八条第一款（构成要件） | 银行或者其他金融机构的工作人员 ∧ 违反规定 ∧ 为他人出具 ∧ （信用证 ∨ 其他保函 ∨ 票据 ∨ 存单 ∨ 资信证明，三值强 Kleene 析取） ∧ 情节严重 → 构成要件成立；主体、违反规定、为他人出具、五种金融票证之一或情节严重任一要件不成立的不成立。 | `art188_elements_iff`, `art188_elements_negated_iff`, `art188_elements_edges` |
| 第一百八十八条第一款（五种金融票证析取） | 信用证 ∨ 其他保函 ∨ 票据 ∨ 存单 ∨ 资信证明按三值强 Kleene 析取：任一种成立即成立，五种均否定方为否定，其余为未定。 | `art188_qualifying_instruments_established_iff`, `art188_qualifying_instruments_negated_iff` |
| 第一百八十八条第一款（两档法定刑） | 构成要件成立 ∧ 情节特别严重否定 → 基本档（处五年以下有期徒刑或者拘役）；构成要件成立 ∧ 情节特别严重 → 加重档（处五年以上有期徒刑）；两档互斥。 | `art188_penalty_tiers_iff`, `art188_penalty_tiers_negated_iff`, `art188_penalty_tiers_exclusive`, `art188_penalty_tiers_edges` |
| 基本档有期徒刑幅度 | “处五年以下有期徒刑或者拘役”的有期徒刑部分为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art188_basic_fixed_term_bounds_iff`, `art188_basic_fixed_term_bounds_negated_iff`, `art188_basic_fixed_term_bounds_edges` |
| 加重档有期徒刑幅度 | “处五年以上有期徒刑”的有期徒刑部分为 60 至 180 个月（第99条“以上”包括本数、第45条十五年上限）。 | `art188_aggravated_fixed_term_bounds_iff`, `art188_aggravated_fixed_term_bounds_negated_iff`, `art188_aggravated_fixed_term_bounds_edges` |
| 第一百八十八条第二款（单位犯罪转致） | 单位 ∧ 犯第188条第1款之罪 → 第2款成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。 | `art188_unit_crime_iff`, `art188_unit_crime_negated_iff`, `art188_unit_crime_edges` |

**未纳入本模块。** “银行或者其他金融机构的工作人员”“违反规定”“为他人出具”“信用证”“其他保函”“票据”“存单”“资信证明”“情节严重”“情节特别严重”“单位”“直接负责的主管人员和其他直接责任人员”的认定，拘役、自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第188条第1款构成要件为“银行或者其他金融机构的工作人员 ∧ 违反规定 ∧ 为他人出具 ∧ （信用证 ∨ 其他保函 ∨ 票据 ∨ 存单 ∨ 资信证明） ∧ 情节严重”，五种金融票证按三值强 Kleene 析取判断；两档法定刑按“情节特别严重”排他划分；有期徒刑月数依第45条与第99条核定为基本档 6–60 个月、加重档 60–180 个月；第2款为单位犯前款罪的双罚转致。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；两档法定刑另证互斥。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IllegalFinancialInstrumentsIssuanceCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IllegalFinancialInstrumentsIssuanceCrime.lean --check-downstream`（结果见专题）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第188条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-illegal-financial-instruments.json`](../../../data/semantic_coverage/criminal-illegal-financial-instruments.json)。
