## 《刑法》第一百九十条：逃汇罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百九十条：公司、企业或者其他单位，违反国家规定，擅自将外汇存放境外，或者将境内的外汇非法转移到境外，数额较大的，对单位判处逃汇数额百分之五以上百分之三十以下罚金，并对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑或者拘役；数额巨大或者有其他严重情节的，对单位判处逃汇数额百分之五以上百分之三十以下罚金，并对其直接负责的主管人员和其他直接责任人员，处五年以上有期徒刑。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数与罚金百分比区间核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ForeignExchangeEvasionCrime` · 命名空间 `CnLaw.Semantics.CriminalForeignExchangeEvasion`。与同节其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百九十条（构成要件） | 公司、企业或者其他单位 ∧ 违反国家规定 ∧ （擅自将外汇存放境外 ∨ 将境内的外汇非法转移到境外） ∧ 数额较大 → 构成要件成立；单位主体、违反国家规定、两种逃汇行为之一或数额较大任一要件不成立的不成立。 | `art190_elements_iff`, `art190_elements_negated_iff`, `art190_elements_edges` |
| 第一百九十条（两档法定刑） | 构成要件成立 ∧ 数额巨大否定 ∧ 有其他严重情节否定 → 基本档（对单位判处逃汇数额百分之五以上百分之三十以下罚金，并对直接负责的主管人员和其他直接责任人员处五年以下有期徒刑或者拘役）；构成要件成立 ∧ （数额巨大 ∨ 有其他严重情节） → 加重档（对单位判处逃汇数额百分之五以上百分之三十以下罚金，并对责任人员处五年以上有期徒刑）；两档互斥。 | `art190_penalty_tiers_iff`, `art190_penalty_tiers_negated_iff`, `art190_penalty_tiers_exclusive`, `art190_penalty_tiers_edges` |
| 基本档责任人员有期徒刑幅度 | “处五年以下有期徒刑或者拘役”的有期徒刑部分为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art190_basic_responsible_fixed_term_bounds_iff`, `art190_basic_responsible_fixed_term_bounds_negated_iff`, `art190_basic_responsible_fixed_term_bounds_edges` |
| 加重档责任人员有期徒刑幅度 | “处五年以上有期徒刑”的有期徒刑部分为 60 至 180 个月（第99条“以上”包括本数、第45条十五年上限）。 | `art190_aggravated_responsible_fixed_term_bounds_iff`, `art190_aggravated_responsible_fixed_term_bounds_negated_iff`, `art190_aggravated_responsible_fixed_term_bounds_edges` |
| 对单位判处的罚金区间 | 逃汇数额百分之五以上百分之三十以下：逃汇数额 ≤ 20 × 罚金 ∧ 10 × 罚金 ≤ 3 × 逃汇数额（含本数，以整数分交叉相乘精确表示）；逃汇数额 0 分时仅罚金 0 分成立；两档适用同一幅度。 | `art190_unit_fine_range_iff`, `art190_unit_fine_range_negated_iff`, `art190_unit_fine_range_edges` |

**未纳入本模块。** “公司、企业或者其他单位”“违反国家规定”“擅自将外汇存放境外”“将境内的外汇非法转移到境外”“数额较大”“数额巨大”“有其他严重情节”“逃汇数额”“直接负责的主管人员和其他直接责任人员”的认定（含具体数额标准），拘役、罚金数额的裁量、自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第190条构成要件为“公司、企业或者其他单位 ∧ 违反国家规定 ∧ （擅自将外汇存放境外 ∨ 将境内的外汇非法转移到境外） ∧ 数额较大”；两档法定刑按“数额巨大 ∨ 有其他严重情节”排他划分；责任人员有期徒刑月数依第45条与第99条核定为基本档 6–60 个月、加重档 60–180 个月；对单位判处的罚金以整数分交叉相乘不等式核验逃汇数额 5%–30% 闭区间（逃汇数额 0 分时仅罚金 0 分成立，两档同此幅度）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；两档法定刑另证互斥。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ForeignExchangeEvasionCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ForeignExchangeEvasionCrime.lean --check-downstream`（结果见专题）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第190条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-foreign-exchange-evasion.json`](../../../data/semantic_coverage/criminal-foreign-exchange-evasion.json)。
