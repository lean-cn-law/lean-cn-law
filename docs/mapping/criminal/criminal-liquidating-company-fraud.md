## 《刑法》第一百六十二条：妨害清算罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百六十二条：公司、企业进行清算时，隐匿财产，对资产负债表或者财产清单作虚伪记载或者在未清偿债务前分配公司、企业财产，严重损害债权人或者其他人利益的，对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数与罚金幅度核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.LiquidatingCompanyFraudCrime` · 命名空间 `CnLaw.Semantics.CriminalLiquidatingCompanyFraud`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第162条（构成要件） | 公司、企业进行清算时 ∧ 实施隐匿财产、虚伪记载或者未清偿债务前分配财产的行为 ∧ 严重损害债权人或者其他人利益 ∧ 处罚对象为直接负责的主管人员和其他直接责任人员 → 构成要件成立。 | `art162_elements_iff`, `art162_elements_negated_iff`, `art162_elements_edges` |
| 第162条有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art162_fixed_term_bounds_iff`, `art162_fixed_term_bounds_negated_iff`, `art162_fixed_term_bounds_edges` |
| 第162条罚金幅度 | 2,000,000 分至 20,000,000 分（二万元以上二十万元以下，含本数，1 元 = 100 分）；并处或者单处罚金的选择不在本模型。 | `art162_fine_bounds_iff`, `art162_fine_bounds_negated_iff`, `art162_fine_bounds_edges` |

**未纳入本模块。** “公司、企业进行清算时”“隐匿财产”“虚伪记载”“未清偿债务前分配”“严重损害债权人或者其他人利益”“直接负责的主管人员和其他直接责任人员”的认定，拘役，并处或者单处罚金的选择，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第162条构成要件为四要件合取（第二要件聚合条文明列的行为方式）；有期徒刑月数依第45条与第99条核定（6–60）；罚金幅度依第99条“以上、以下”包括本数为 2,000,000–20,000,000 分。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LiquidatingCompanyFraudCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/LiquidatingCompanyFraudCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第162条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-liquidating-company-fraud.json`](../../../data/semantic_coverage/criminal-liquidating-company-fraud.json)。
