## 《刑法》第一百七十九条：擅自发行股票、公司、企业债券罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百七十九条：第一款，未经国家有关主管部门批准，擅自发行股票或者公司、企业债券，数额巨大、后果严重或者有其他严重情节的，处五年以下有期徒刑或者拘役，并处或者单处非法募集资金金额百分之一以上百分之五以下罚金。第二款，单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑或者拘役。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数与罚金百分比区间核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.UnauthorizedSecuritiesIssuanceCrime` · 命名空间 `CnLaw.Semantics.CriminalUnauthorizedSecuritiesIssuance`。与同节其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百七十九条第一款（构成要件） | 未经国家有关主管部门批准 ∧ （擅自发行股票 ∨ 擅自发行公司、企业债券） ∧ （数额巨大 ∨ 后果严重 ∨ 有其他严重情节） → 构成要件成立；任一要件不成立的不成立。 | `art179_elements_iff`, `art179_elements_negated_iff`, `art179_elements_edges` |
| 第一百七十九条第一款有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。 | `art179_fixed_term_bounds_iff`, `art179_fixed_term_bounds_negated_iff`, `art179_fixed_term_bounds_edges` |
| 第一百七十九条第一款罚金区间 | 非法募集资金金额百分之一以上百分之五以下：非法募集资金金额 ≤ 100 × 罚金 ∧ 100 × 罚金 ≤ 5 × 非法募集资金金额（含本数，以整数分交叉相乘精确表示）；非法募集资金金额 0 分时仅罚金 0 分成立。 | `art179_fine_range_iff`, `art179_fine_range_negated_iff`, `art179_fine_range_edges` |
| 第一百七十九条第二款（单位犯罪） | 单位 ∧ 犯前款罪 → 对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员处五年以下有期徒刑或者拘役。 | `art179_unit_crime_iff`, `art179_unit_crime_negated_iff`, `art179_unit_crime_edges` |
| 单位犯罪责任人员有期徒刑幅度 | “处五年以下有期徒刑或者拘役”的有期徒刑部分为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art179_unit_responsible_fixed_term_bounds_iff`, `art179_unit_responsible_fixed_term_bounds_negated_iff`, `art179_unit_responsible_fixed_term_bounds_edges` |

**未纳入本模块。** “未经国家有关主管部门批准”“擅自发行”“股票”“公司、企业债券”“数额巨大”“后果严重”“有其他严重情节”“非法募集资金金额”“单位”“直接负责的主管人员和其他直接责任人员”的认定（含具体数额标准），拘役、罚金数额的裁量、“并处或者单处”的具体适用、对单位判处罚金的幅度、自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第179条第1款构成要件为“未经国家有关主管部门批准 ∧ （擅自发行股票 ∨ 擅自发行公司、企业债券） ∧ （数额巨大 ∨ 后果严重 ∨ 有其他严重情节）”；有期徒刑月数依第45条与第99条核定为 6–60 个月；罚金以整数分交叉相乘不等式核验非法募集资金金额 1%–5% 闭区间（非法募集资金金额 0 分时仅罚金 0 分成立）；第2款为单位犯罪双罚转致，责任人员“五年以下”有期徒刑部分为 6–60 个月。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.UnauthorizedSecuritiesIssuanceCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/UnauthorizedSecuritiesIssuanceCrime.lean --check-downstream`（结果见专题）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第179条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-unauthorized-securities-issuance.json`](../../../data/semantic_coverage/criminal-unauthorized-securities-issuance.json)。
