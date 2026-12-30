## 《刑法》第一百五十八条：虚报注册资本罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百五十八条：申请公司登记使用虚假证明文件或者采取其他欺诈手段虚报注册资本，欺骗公司登记主管部门，取得公司登记，虚报注册资本数额巨大、后果严重或者有其他严重情节的，处三年以下有期徒刑或者拘役，并处或者单处虚报注册资本金额百分之一以上百分之五以下罚金。单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处三年以下有期徒刑或者拘役。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数与罚金比例核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.FalseRegisteredCapitalCrime` · 命名空间 `CnLaw.Semantics.CriminalFalseRegisteredCapital`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第158条第一款（构成要件） | 使用虚假证明文件或者采取其他欺诈手段虚报注册资本 ∧ 欺骗公司登记主管部门并取得公司登记 ∧ （虚报注册资本数额巨大、后果严重或者有其他严重情节） → 构成要件成立。 | `art158_elements_iff`, `art158_elements_negated_iff`, `art158_elements_edges` |
| 第158条有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art158_fixed_term_bounds_iff`, `art158_fixed_term_bounds_negated_iff`, `art158_fixed_term_bounds_edges` |
| 第158条罚金比例幅度 | 100 × 罚金 ≥ 虚报注册资本金额 ∧ 100 × 罚金 ≤ 5 × 虚报注册资本金额（1% 至 5%，含两端，以分为单位）。 | `art158_fine_bounds_iff`, `art158_fine_bounds_negated_iff`, `art158_fine_bounds_edges` |

**未纳入本模块。** “虚假证明文件”“其他欺诈手段”“公司登记主管部门”“取得公司登记”“数额巨大、后果严重或者有其他严重情节”的认定，拘役，并处或者单处罚金的选择，第二款单位犯罪与对单位判处罚金、直接负责的主管人员和其他直接责任人员的处理，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第158条第一款构成要件为三要件合取（第三要件聚合条文明列的三种情形）；有期徒刑月数依第45条与第99条核定（6–36）；罚金比例为虚报注册资本金额 1% 至 5% 的闭区间。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FalseRegisteredCapitalCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FalseRegisteredCapitalCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第158条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-false-registered-capital.json`](../../../data/semantic_coverage/criminal-false-registered-capital.json)。
