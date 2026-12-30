## 《刑法》第一百六十一条：违规披露、不披露重要信息罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百六十一条：依法负有信息披露义务的公司、企业向股东和社会公众提供虚假的或者隐瞒重要事实的财务会计报告，或者对依法应当披露的其他重要信息不按照规定披露，严重损害股东或者其他人利益，或者有其他严重情节的，对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑或者拘役，并处或者单处罚金；情节特别严重的，处五年以上十年以下有期徒刑，并处罚金。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.DisclosureViolationCrime` · 命名空间 `CnLaw.Semantics.CriminalDisclosureViolation`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第161条第一款（构成要件） | 依法负有信息披露义务的公司、企业 ∧ 实施违规披露或者不按规定披露行为 ∧ 严重损害股东或者其他人利益或者有其他严重情节 ∧ 处罚对象为直接负责的主管人员和其他直接责任人员 → 构成要件成立。 | `art161_elements_iff`, `art161_elements_negated_iff`, `art161_elements_edges` |
| 第161条第一款（两档法定刑） | 构成要件成立 ∧ 情节未达特别严重 → 基本档（五年以下有期徒刑或者拘役，并处或者单处罚金）；构成要件成立 ∧ 情节特别严重 → 加重档（五年以上十年以下有期徒刑，并处罚金）；两档互斥。 | `art161_penalty_tiers_iff`, `art161_penalty_tiers_negated_iff`, `art161_penalty_tiers_exclusive`, `art161_penalty_tiers_edges` |
| 第161条基本档有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。 | `art161_basic_fixed_term_bounds_iff`, `art161_basic_fixed_term_bounds_negated_iff`, `art161_basic_fixed_term_bounds_edges` |
| 第161条加重档有期徒刑幅度 | 五年以上十年以下为 60 至 120 个月（第99条“以上、以下”包括本数）；罚金不在本模型。 | `art161_aggravated_fixed_term_bounds_iff`, `art161_aggravated_fixed_term_bounds_negated_iff`, `art161_aggravated_fixed_term_bounds_edges` |

**未纳入本模块。** “信息披露义务”“虚假的或者隐瞒重要事实的财务会计报告”“不按照规定披露”“严重损害股东或者其他人利益”“其他严重情节”“情节特别严重”的认定，拘役、罚金，第二款控股股东、实际控制人的处罚，第三款单位控股股东、实际控制人犯罪，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第161条第一款构成要件为四要件合取（第二、三要件聚合条文明列的行为方式与情形）；法定刑分基本档与情节特别严重档（两档互斥）；有期徒刑月数依第45条与第99条核定（6–60、60–120）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DisclosureViolationCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DisclosureViolationCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第161条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-disclosure-violation.json`](../../../data/semantic_coverage/criminal-disclosure-violation.json)。
