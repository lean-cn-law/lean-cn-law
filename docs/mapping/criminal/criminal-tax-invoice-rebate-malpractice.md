## 《刑法》第四百零五条：徇私舞弊发售发票、抵扣税款、出口退税罪、违法提供出口退税凭证罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百零五条（两款）：第1款税务机关的工作人员违反法律、行政法规的规定，在办理发售发票、抵扣税款、出口退税工作中，徇私舞弊，致使国家利益遭受重大损失的，处五年以下有期徒刑或者拘役；致使国家利益遭受特别重大损失的，处五年以上有期徒刑。第2款其他国家机关工作人员违反国家规定，在提供出口货物报关单、出口收汇核销单等出口退税凭证的工作中，徇私舞弊，致使国家利益遭受重大损失的，依照前款的规定处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.TaxInvoiceRebateMalpracticeCrime` · 命名空间 `CnLaw.Semantics.CriminalTaxInvoiceRebateMalpractice`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第405条第1款（构成要件） | 税务机关的工作人员违反法律、行政法规的规定 ∧ 在办理发售发票、抵扣税款、出口退税工作中徇私舞弊 ∧ 致使国家利益遭受重大损失 → 构成要件成立。 | `art405_para1_elements_iff`, `art405_para1_elements_negated_iff`, `art405_para1_elements_edges` |
| 第405条第1款（两档法定刑） | 构成要件成立 ∧ 未致使特别重大损失 → 基本档；构成要件成立 ∧ 致使特别重大损失 → 加重档；两档互斥。 | `art405_penalty_tiers_iff`, `art405_penalty_tiers_negated_iff`, `art405_penalty_tiers_exclusive`, `art405_penalty_tiers_edges` |
| 第405条第1款基本档有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art405_basic_fixed_term_bounds_iff`, `art405_basic_fixed_term_bounds_negated_iff`, `art405_basic_fixed_term_bounds_edges` |
| 第405条第1款加重档有期徒刑幅度 | 五年以上有期徒刑依第45条上限十五年为 60 至 180 个月（第99条“以上”包括本数）。 | `art405_aggravated_fixed_term_bounds_iff`, `art405_aggravated_fixed_term_bounds_negated_iff`, `art405_aggravated_fixed_term_bounds_edges` |
| 第405条第2款（构成要件） | 其他国家机关工作人员违反国家规定 ∧ 在提供出口货物报关单、出口收汇核销单等出口退税凭证的工作中徇私舞弊 ∧ 致使国家利益遭受重大损失 → 构成要件成立。 | `art405_para2_elements_iff`, `art405_para2_elements_negated_iff`, `art405_para2_elements_edges` |
| 第405条第2款有期徒刑幅度 | 依照前款（第1款）规定处罚：本模型只核对应第1款基本档“五年以下有期徒刑或者拘役”的 6 至 60 个月；第1款特别重大损失档不在本模型。 | `art405_para2_fixed_term_bounds_iff`, `art405_para2_fixed_term_bounds_negated_iff`, `art405_para2_fixed_term_bounds_edges` |

**未纳入本模块。** “税务机关的工作人员”“其他国家机关工作人员”“徇私舞弊”“发售发票、抵扣税款、出口退税工作”“出口退税凭证”“重大损失”“特别重大损失”的认定，自首立功、数罪并罚与宣告刑裁量，以及拘役与第2款依前款处罚中特别重大损失档，均由外部规范或事实核定。

**适用说明。** 第405条两款分别建模：第1款构成要件为三要件合取，法定刑分基本档与特别重大损失档（两档互斥）；第2款构成要件为三要件合取，依照前款处罚；第2款幅度模型只核第1款基本档的五年以下幅度（第1款特别重大损失档不在本模型）。有期徒刑月数依第45条与第99条核定（6–60、60–180）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TaxInvoiceRebateMalpracticeCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TaxInvoiceRebateMalpracticeCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第405条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-tax-invoice-rebate-malpractice.json`](../../../data/semantic_coverage/criminal-tax-invoice-rebate-malpractice.json)。
