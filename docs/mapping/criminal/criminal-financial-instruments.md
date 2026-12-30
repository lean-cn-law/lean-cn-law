## 《刑法》第一百七十七条：伪造、变造金融票证罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百七十七条：有下列情形之一，伪造、变造金融票证的，处五年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金；情节严重的，处五年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金；情节特别严重的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产：（一）伪造、变造汇票、本票、支票的；（二）伪造、变造委托收款凭证、汇款凭证、银行存单等其他银行结算凭证的；（三）伪造、变造信用证或者附随的单据、文件的；（四）伪造信用卡的。单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数与罚金区间核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.FinancialInstrumentsCrime` · 命名空间 `CnLaw.Semantics.CriminalFinancialInstruments`。与同节其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百七十七条第一款（第（一）至（四）项情形之构成要件） | 第（一）项伪造、变造汇票、本票、支票 ∨ 第（二）项伪造、变造委托收款凭证、汇款凭证、银行存单等其他银行结算凭证 ∨ 第（三）项伪造、变造信用证或者附随的单据、文件 ∨ 第（四）项伪造信用卡（三值强 Kleene 析取：任一项成立即成立，四项均否定方为否定，其余为未定）→ 构成要件成立；四项均不成立的不成立。 | `art177_any_item_established_iff`, `art177_any_item_negated_iff`, `art177_elements_iff`, `art177_elements_negated_iff`, `art177_elements_edges` |
| 第一百七十七条第一款（三档法定刑） | 构成要件成立 ∧ 情节严重、情节特别严重均否定 → 基本档；构成要件成立 ∧ 情节严重成立、情节特别严重否定 → 情节严重档；构成要件成立 ∧ 情节特别严重成立 → 情节特别严重档；三档互斥。 | `art177_penalty_tiers_iff`, `art177_penalty_tiers_negated_iff`, `art177_penalty_tiers_exclusive`, `art177_penalty_tiers_edges` |
| 基本档有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。 | `art177_basic_fixed_term_bounds_iff`, `art177_basic_fixed_term_bounds_negated_iff`, `art177_basic_fixed_term_bounds_edges` |
| 情节严重档有期徒刑幅度 | 五年以上十年以下为 60 至 120 个月（第99条“以上”“以下”包括本数）；罚金不在本模型。 | `art177_serious_fixed_term_bounds_iff`, `art177_serious_fixed_term_bounds_negated_iff`, `art177_serious_fixed_term_bounds_edges` |
| 情节特别严重档有期徒刑幅度 | 十年以上有期徒刑或者无期徒刑的有期徒刑部分为 120 至 180 个月（第45条十五年上限、第99条“以上”包括本数）；无期徒刑、罚金、没收财产不在本模型。 | `art177_especially_serious_fixed_term_bounds_iff`, `art177_especially_serious_fixed_term_bounds_negated_iff`, `art177_especially_serious_fixed_term_bounds_edges` |
| 基本档罚金幅度 | 二万元以上二十万元以下为 2_000_000 至 20_000_000 分（含本数）；“并处或者单处”的具体适用不在本模型。 | `art177_basic_fine_range_iff`, `art177_basic_fine_range_negated_iff`, `art177_basic_fine_range_edges` |
| 情节严重档罚金幅度 | 五万元以上五十万元以下为 5_000_000 至 50_000_000 分（含本数）。 | `art177_serious_fine_range_iff`, `art177_serious_fine_range_negated_iff`, `art177_serious_fine_range_edges` |
| 情节特别严重档罚金幅度 | 五万元以上五十万元以下为 5_000_000 至 50_000_000 分（含本数）；该档“没收财产”不在本模型。 | `art177_especially_serious_fine_range_iff`, `art177_especially_serious_fine_range_negated_iff`, `art177_especially_serious_fine_range_edges` |
| 第一百七十七条第二款（单位犯罪） | 单位 ∧ 犯前款罪 → 对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员依照前款的规定处罚。 | `art177_unit_crime_iff`, `art177_unit_crime_negated_iff`, `art177_unit_crime_edges` |

**未纳入本模块。** “汇票、本票、支票”“委托收款凭证、汇款凭证、银行存单等其他银行结算凭证”“信用证或者附随的单据、文件”“信用卡”“情节严重”“情节特别严重”“单位”“直接负责的主管人员和其他直接责任人员”的认定，拘役、无期徒刑、没收财产、罚金的具体适用、“并处或者单处”的裁量、自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第177条第1款构成要件为第（一）至（四）项情形之一（三值强 Kleene 析取）；三档法定刑按情节特别严重优先于情节严重、情节严重优先于基本档排他划分；有期徒刑月数依第45条与第99条核定（6–60、60–120、120–180），情节特别严重档为“十年以上有期徒刑或者无期徒刑”，本模型只核有期徒刑部分；三档罚金依次为二万元以上二十万元以下、五万元以上五十万元以下、五万元以上五十万元以下（后者含“没收财产”选择）；第2款为单位犯罪双罚转致。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；三档法定刑另证互斥。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FinancialInstrumentsCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FinancialInstrumentsCrime.lean --check-downstream`（结果见专题）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第177条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-financial-instruments.json`](../../../data/semantic_coverage/criminal-financial-instruments.json)。
