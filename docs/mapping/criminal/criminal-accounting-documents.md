## 《刑法》第一百六十二条之一：隐匿、故意销毁会计凭证、会计帐簿、财务会计报告罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百六十二条之一：隐匿或者故意销毁依法应当保存的会计凭证、会计帐簿、财务会计报告，情节严重的，处五年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金。单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.AccountingDocumentsCrime` · 命名空间 `CnLaw.Semantics.CriminalAccountingDocuments`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第162条之一第一款（构成要件） | 隐匿或者故意销毁依法应当保存的会计凭证、会计帐簿、财务会计报告 ∧ 情节严重 → 构成要件成立。 | `art162_1_elements_iff`, `art162_1_elements_negated_iff`, `art162_1_elements_edges` |
| 第162条之一第一款有期徒刑幅度 | 五年以下 = 6–60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art162_1_fixed_term_bounds_iff`, `art162_1_fixed_term_bounds_negated_iff`, `art162_1_fixed_term_bounds_edges` |
| 第162条之一第一款罚金幅度 | 20,000–200,000 元（二万元以上二十万元以下，含本数）。 | `art162_1_fine_bounds_iff`, `art162_1_fine_bounds_negated_iff`, `art162_1_fine_bounds_edges` |
| 第162条之一第二款（单位犯罪） | 单位犯前款罪 → 对单位判处罚金，并对直接负责的主管人员和其他直接责任人员依照前款处罚。 | `art162_1_unit_crime_iff`, `art162_1_unit_crime_negated_iff`, `art162_1_unit_crime_edges` |

**未纳入本模块。** “隐匿或者故意销毁”“依法应当保存的会计凭证、会计帐簿、财务会计报告”“情节严重”“直接负责的主管人员和其他直接责任人员”的认定与宣告刑裁量，拘役，均由外部规范或事实核定。

**适用说明。** 第162条之一第一款构成要件为二要件合取；有期徒刑月数依第45条与第99条核定（6–60）；罚金依第99条核定（20,000–200,000 元闭区间）；第二款单位犯罪。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AccountingDocumentsCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.AccountingDocumentsCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第162条之一.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-accounting-documents.json`](../../../data/semantic_coverage/criminal-accounting-documents.json)。
