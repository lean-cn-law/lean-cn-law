## 《刑法》第一百六十条：欺诈发行证券罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百六十条：在招股说明书、认股书、公司、企业债券募集办法等发行文件中隐瞒重要事实或者编造重大虚假内容，发行股票或者公司、企业债券、存托凭证或者国务院依法认定的其他证券，数额巨大、后果严重或者有其他严重情节的，处五年以下有期徒刑或者拘役，并处或者单处罚金；数额特别巨大、后果特别严重或者有其他特别严重情节的，处五年以上有期徒刑，并处罚金。控股股东、实际控制人组织、指使实施前款行为的，处五年以下有期徒刑或者拘役，并处或者单处非法募集资金金额百分之二十以上一倍以下罚金；数额特别巨大、后果特别严重或者有其他特别严重情节的，处五年以上有期徒刑，并处非法募集资金金额百分之二十以上一倍以下罚金。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数与罚金比例核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.FraudulentSecuritiesIssuanceCrime` · 命名空间 `CnLaw.Semantics.CriminalFraudulentSecuritiesIssuance`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第160条第一款（构成要件） | 在发行文件中隐瞒重要事实或者编造重大虚假内容 ∧ 发行相应证券 ∧ （数额巨大、后果严重或者有其他严重情节） → 构成要件成立。 | `art160_elements_iff`, `art160_elements_negated_iff`, `art160_elements_edges` |
| 第160条第一款（两档法定刑） | 构成要件成立 ∧ 未达特别严重情节 → 基本档（五年以下有期徒刑或者拘役，并处或者单处罚金）；构成要件成立 ∧ 特别严重情节 → 加重档（五年以上有期徒刑，并处罚金）；两档互斥。 | `art160_penalty_tiers_iff`, `art160_penalty_tiers_negated_iff`, `art160_penalty_tiers_exclusive`, `art160_penalty_tiers_edges` |
| 第160条基本档有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型的量刑幅度之列。 | `art160_basic_fixed_term_bounds_iff`, `art160_basic_fixed_term_bounds_negated_iff`, `art160_basic_fixed_term_bounds_edges` |
| 第160条加重档有期徒刑幅度 | 五年以上有期徒刑依第45条上限十五年为 60 至 180 个月（第99条“以上”包括本数）；罚金不在本模型的量刑幅度之列。 | `art160_aggravated_fixed_term_bounds_iff`, `art160_aggravated_fixed_term_bounds_negated_iff`, `art160_aggravated_fixed_term_bounds_edges` |
| 第160条第二款罚金比例幅度 | 100 × 罚金 ≥ 20 × 非法募集资金金额 ∧ 100 × 罚金 ≤ 100 × 非法募集资金金额（20% 至 100%（一倍），含两端，以分为单位）。 | `art160_fine_ratio_bounds_iff`, `art160_fine_ratio_bounds_negated_iff`, `art160_fine_ratio_bounds_edges` |

**未纳入本模块。** “发行文件”“隐瞒重要事实或者编造重大虚假内容”“证券类别”“数额巨大、后果严重或者有其他严重情节”“特别巨大、特别严重或者特别严重情节”的认定，拘役、罚金，第二款控股股东、实际控制人组织、指使实施与第三款单位犯罪，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第160条第一款构成要件为三要件合取（第二、三要件聚合条文明列的证券类别与情形）；法定刑分基本档与特别严重档（两档互斥）；有期徒刑月数依第45条与第99条核定（6–60、60–180）；第二款罚金比例为非法募集资金金额 20% 至 100% 的闭区间。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FraudulentSecuritiesIssuanceCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FraudulentSecuritiesIssuanceCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第160条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-fraudulent-securities-issuance.json`](../../../data/semantic_coverage/criminal-fraudulent-securities-issuance.json)。
