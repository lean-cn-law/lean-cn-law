## 《刑法》第一百七十八条：伪造、变造国家有价证券罪；伪造、变造股票、公司、企业债券罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百七十八条：第一款，伪造、变造国库券或者国家发行的其他有价证券，数额较大的，处三年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金；数额巨大的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金；数额特别巨大的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产。第二款，伪造、变造股票或者公司、企业债券，数额较大的，处三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金；数额巨大的，处三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金。第三款，单位犯前两款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前两款的规定处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数与罚金区间核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ForgingAlteringSecuritiesCrime` · 命名空间 `CnLaw.Semantics.CriminalForgingAlteringSecurities`。与同节其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百七十八条第一款（构成要件） | （伪造 ∨ 变造） ∧ （国库券 ∨ 国家发行的其他有价证券） ∧ 数额较大 → 构成要件成立；行为、对象或数额任一要件不成立的不成立。 | `art178_para1_elements_iff`, `art178_para1_elements_negated_iff`, `art178_para1_elements_edges` |
| 第一百七十八条第一款（三档法定刑） | 构成要件成立 ∧ 数额巨大否定 ∧ 数额特别巨大否定 → 基本档（三年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金）；构成要件成立 ∧ 数额巨大成立 ∧ 数额特别巨大否定 → 数额巨大档（三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金）；构成要件成立 ∧ 数额特别巨大成立 → 数额特别巨大档（十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产）；三档互斥。 | `art178_para1_penalty_tiers_iff`, `art178_para1_penalty_tiers_negated_iff`, `art178_para1_penalty_tiers_exclusive`, `art178_para1_penalty_tiers_edges` |
| 第一款基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。 | `art178_para1_basic_fixed_term_bounds_iff`, `art178_para1_basic_fixed_term_bounds_negated_iff`, `art178_para1_basic_fixed_term_bounds_edges` |
| 第一款数额巨大档有期徒刑幅度 | 三年以上十年以下为 36 至 120 个月（第99条“以上”“以下”包括本数）；罚金不在本模型。 | `art178_para1_huge_fixed_term_bounds_iff`, `art178_para1_huge_fixed_term_bounds_negated_iff`, `art178_para1_huge_fixed_term_bounds_edges` |
| 第一款数额特别巨大档有期徒刑部分幅度 | 十年以上有期徒刑部分为 120 至 180 个月（第45条十五年上限、第99条“以上”包括本数）；无期徒刑、罚金、没收财产不在本模型。 | `art178_para1_especially_huge_fixed_term_bounds_iff`, `art178_para1_especially_huge_fixed_term_bounds_negated_iff`, `art178_para1_especially_huge_fixed_term_bounds_edges` |
| 第一款基本档罚金区间 | 二万元以上二十万元以下：2_000_000 ≤ 罚金 ≤ 20_000_000 分（含本数）；“并处或者单处”仅核罚金数额区间。 | `art178_para1_basic_fine_range_iff`, `art178_para1_basic_fine_range_negated_iff`, `art178_para1_basic_fine_range_edges` |
| 第一款数额巨大档与特别巨大档罚金区间 | 两档均为五万元以上五十万元以下：5_000_000 ≤ 罚金 ≤ 50_000_000 分（含本数）；特别巨大档“没收财产”不在本模型。 | `art178_para1_aggravated_fine_range_iff`, `art178_para1_aggravated_fine_range_negated_iff`, `art178_para1_aggravated_fine_range_edges` |
| 第一百七十八条第二款（构成要件） | （伪造 ∨ 变造） ∧ （股票 ∨ 公司、企业债券） ∧ 数额较大 → 构成要件成立；行为、对象或数额任一要件不成立的不成立。 | `art178_para2_elements_iff`, `art178_para2_elements_negated_iff`, `art178_para2_elements_edges` |
| 第一百七十八条第二款（两档法定刑） | 构成要件成立 ∧ 数额巨大否定 → 基本档（三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金）；构成要件成立 ∧ 数额巨大成立 → 数额巨大档（三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金）；两档互斥。 | `art178_para2_penalty_tiers_iff`, `art178_para2_penalty_tiers_negated_iff`, `art178_para2_penalty_tiers_exclusive`, `art178_para2_penalty_tiers_edges` |
| 第二款基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。 | `art178_para2_basic_fixed_term_bounds_iff`, `art178_para2_basic_fixed_term_bounds_negated_iff`, `art178_para2_basic_fixed_term_bounds_edges` |
| 第二款数额巨大档有期徒刑幅度 | 三年以上十年以下为 36 至 120 个月（第99条“以上”“以下”包括本数）；罚金不在本模型。 | `art178_para2_huge_fixed_term_bounds_iff`, `art178_para2_huge_fixed_term_bounds_negated_iff`, `art178_para2_huge_fixed_term_bounds_edges` |
| 第二款基本档罚金区间 | 一万元以上十万元以下：1_000_000 ≤ 罚金 ≤ 10_000_000 分（含本数）；“并处或者单处”仅核罚金数额区间。 | `art178_para2_basic_fine_range_iff`, `art178_para2_basic_fine_range_negated_iff`, `art178_para2_basic_fine_range_edges` |
| 第二款数额巨大档罚金区间 | 二万元以上二十万元以下：2_000_000 ≤ 罚金 ≤ 20_000_000 分（含本数）。 | `art178_para2_huge_fine_range_iff`, `art178_para2_huge_fine_range_negated_iff`, `art178_para2_huge_fine_range_edges` |
| 第一百七十八条第三款（单位犯罪） | 单位 ∧ （犯第178条第1款罪 ∨ 犯第178条第2款罪） → 第178条第3款成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员依照前两款的规定处罚。 | `art178_unit_crime_iff`, `art178_unit_crime_negated_iff`, `art178_unit_crime_edges` |

**未纳入本模块。** “伪造”“变造”“国库券”“国家发行的其他有价证券”“股票”“公司、企业债券”“数额较大”“数额巨大”“数额特别巨大”“单位”“直接负责的主管人员和其他直接责任人员”的认定（含具体数额标准），拘役、无期徒刑、没收财产、罚金数额的裁量、“并处或者单处”的具体适用、对单位判处罚金的幅度、依照前两款的量刑、自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第178条第1款为“（伪造 ∨ 变造） ∧ （国库券 ∨ 国家发行的其他有价证券） ∧ 数额较大”，第2款为“（伪造 ∨ 变造） ∧ （股票 ∨ 公司、企业债券） ∧ 数额较大”；两款三档/两档法定刑按升档情节优先排他划分；有期徒刑月数依第45条与第99条核定（6–36、36–120、120–180）；罚金以整数分核验闭区间（第1款二万元以上二十万元以下、五万元以上五十万元以下；第2款一万元以上十万元以下、二万元以上二十万元以下）；第3款为单位犯罪双罚转致。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；多档法定刑另证互斥。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ForgingAlteringSecuritiesCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ForgingAlteringSecuritiesCrime.lean --check-downstream`（结果见专题）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第178条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-forging-altering-securities.json`](../../../data/semantic_coverage/criminal-forging-altering-securities.json)。
