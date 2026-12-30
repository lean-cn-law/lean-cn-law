## 《刑法》第一百五十九条：虚假出资、抽逃出资罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百五十九条：公司发起人、股东违反公司法的规定未交付货币、实物或者未转移财产权，虚假出资，或者在公司成立后又抽逃其出资，数额巨大、后果严重或者有其他严重情节的，处五年以下有期徒刑或者拘役，并处或者单处虚假出资金额或者抽逃出资金额百分之二以上百分之十以下罚金。单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑或者拘役。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数与罚金比例核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.FalseCapitalContributionCrime` · 命名空间 `CnLaw.Semantics.CriminalFalseCapitalContribution`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第159条第一款（构成要件） | 公司发起人、股东 ∧ 实施虚假出资或者抽逃出资行为 ∧ （数额巨大、后果严重或者有其他严重情节） → 构成要件成立。 | `art159_elements_iff`, `art159_elements_negated_iff`, `art159_elements_edges` |
| 第159条有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art159_fixed_term_bounds_iff`, `art159_fixed_term_bounds_negated_iff`, `art159_fixed_term_bounds_edges` |
| 第159条罚金比例幅度 | 100 × 罚金 ≥ 2 × 基数额 ∧ 100 × 罚金 ≤ 10 × 基数额（2% 至 10%，含两端，以分为单位）。 | `art159_fine_bounds_iff`, `art159_fine_bounds_negated_iff`, `art159_fine_bounds_edges` |

**未纳入本模块。** “违反公司法的规定”“未交付货币、实物或者未转移财产权”“虚假出资”“抽逃出资”“数额巨大、后果严重或者有其他严重情节”的认定，拘役，并处或者单处罚金的选择，第二款单位犯罪与对单位判处罚金、直接负责的主管人员和其他直接责任人员的处理，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第159条第一款构成要件为三要件合取（第二、三要件分别聚合条文明列的行为方式与情形）；有期徒刑月数依第45条与第99条核定（6–60）；罚金比例为基数额 2% 至 10% 的闭区间。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FalseCapitalContributionCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FalseCapitalContributionCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第159条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-false-capital-contribution.json`](../../../data/semantic_coverage/criminal-false-capital-contribution.json)。
