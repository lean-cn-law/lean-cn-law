## 《刑法》第一百七十五条之一：骗取贷款、票据承兑、金融票证罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百七十五条之一：以欺骗手段取得银行或者其他金融机构贷款、票据承兑、信用证、保函等，给银行或者其他金融机构造成重大损失的，处三年以下有期徒刑或者拘役，并处或者单处罚金；给银行或者其他金融机构造成特别重大损失或者有其他特别严重情节的，处三年以上七年以下有期徒刑，并处罚金。单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.FraudulentLoansCrime` · 命名空间 `CnLaw.Semantics.CriminalFraudulentLoans`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第175条之一第一款（构成要件） | 以欺骗手段 ∧ 取得银行或者其他金融机构贷款、票据承兑、信用证、保函等 → 构成要件成立。 | `art175_1_elements_iff`, `art175_1_elements_negated_iff`, `art175_1_elements_edges` |
| 第175条之一第一款（两档法定刑） | 构成要件成立 ∧ 造成重大损失 ∧ 未达特别重大损失或特别严重情节 → 三年以下有期徒刑或者拘役，并处或者单处罚金；构成要件成立 ∧ 造成特别重大损失或者有其他特别严重情节 → 三年以上七年以下有期徒刑，并处罚金；两档互斥。 | `art175_1_penalty_tiers_iff`, `art175_1_penalty_tiers_negated_iff`, `art175_1_penalty_tiers_exclusive`, `art175_1_penalty_tiers_edges` |
| 第175条之一第一款有期徒刑幅度 | 基本档 6–36 个月；加重档 36–84 个月。 | `art175_1_basic_fixed_term_bounds_iff`, `art175_1_aggravated_fixed_term_bounds_iff`, 及各 `*_negated_iff`/`*_edges` |
| 第175条之一第二款（单位犯罪） | 单位犯前款罪 → 对单位判处罚金，并对直接负责的主管人员和其他直接责任人员依照前款处罚。 | `art175_1_unit_crime_iff`, `art175_1_unit_crime_negated_iff`, `art175_1_unit_crime_edges` |

**未纳入本模块。** “欺骗手段”“银行或者其他金融机构”“特别重大损失”“其他特别严重情节”“直接负责的主管人员和其他直接责任人员”的认定与宣告刑裁量，拘役，均由外部规范或事实核定。

**适用说明。** 第175条之一第一款构成要件为二要件合取，两档法定刑互斥；有期徒刑月数依第45条与第99条核定（6–36、36–84）；第二款单位犯罪。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FraudulentLoansCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.FraudulentLoansCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第175条之一.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-fraudulent-loans.json`](../../../data/semantic_coverage/criminal-fraudulent-loans.json)。
