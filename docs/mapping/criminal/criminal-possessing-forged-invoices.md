## 《刑法》第二百一十条之一：持有伪造的发票罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百一十条之一：明知是伪造的发票而持有，数量较大的，处二年以下有期徒刑、拘役或者管制，并处罚金；数量巨大的，处二年以上七年以下有期徒刑，并处罚金。单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.PossessingForgedInvoicesCrime` · 命名空间 `CnLaw.Semantics.CriminalPossessingForgedInvoices`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第210条之一第一款（两档法定刑） | 明知是伪造的发票而持有 ∧ 数量较大 ∧ 未达数量巨大 → 二年以下有期徒刑、拘役或者管制，并处罚金；数量巨大 → 二年以上七年以下有期徒刑，并处罚金；两档互斥。 | `art210_1_penalty_tiers_iff`, `art210_1_penalty_tiers_negated_iff`, `art210_1_penalty_tiers_exclusive`, `art210_1_penalty_tiers_edges` |
| 第210条之一第一款有期徒刑幅度 | 基本档 6–24 个月；加重档 24–84 个月。 | `art210_1_basic_fixed_term_bounds_iff`, `art210_1_aggravated_fixed_term_bounds_iff`, 及各 `*_negated_iff`/`*_edges` |
| 第210条之一第二款（单位犯罪） | 单位犯前款罪 → 对单位判处罚金，并对直接负责的主管人员和其他直接责任人员依照前款处罚。 | `art210_1_unit_crime_iff`, `art210_1_unit_crime_negated_iff`, `art210_1_unit_crime_edges` |

**未纳入本模块。** “明知是伪造的发票而持有”“数量较大”“数量巨大”“直接负责的主管人员和其他直接责任人员”的认定与宣告刑裁量，拘役、管制，均由外部规范或事实核定。

**适用说明。** 第210条之一第一款构成要件为“明知持有” ∧ 数量档次两档互斥；有期徒刑月数依第45条与第99条核定（6–24、24–84）；第二款单位犯罪。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PossessingForgedInvoicesCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.PossessingForgedInvoicesCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第210条之一.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-possessing-forged-invoices.json`](../../../data/semantic_coverage/criminal-possessing-forged-invoices.json)。
