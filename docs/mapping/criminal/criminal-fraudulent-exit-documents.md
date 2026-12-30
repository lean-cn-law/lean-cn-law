## 《刑法》第三百一十九条：骗取出境证件罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百一十九条（两款）：第1款以劳务输出、经贸往来或者其他名义，弄虚作假，骗取护照、签证等出境证件，为组织他人偷越国（边）境使用的，处三年以下有期徒刑，并处罚金；情节严重的，处三年以上十年以下有期徒刑，并处罚金。第2款单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.FraudulentExitDocumentsCrime` · 命名空间 `CnLaw.Semantics.CriminalFraudulentExitDocuments`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第319条第1款（构成要件） | 以劳务输出、经贸往来或者其他名义 ∧ 弄虚作假 ∧ 骗取护照、签证等出境证件 ∧ 为组织他人偷越国（边）境使用 → 构成要件成立。 | `art319_elements_iff`, `art319_elements_negated_iff`, `art319_elements_edges` |
| 第319条第1款（两档法定刑） | 构成要件成立 ∧ 不属情节严重 → 基本档（三年以下有期徒刑，并处罚金）；构成要件成立 ∧ 情节严重 → 情节严重档（三年以上十年以下有期徒刑，并处罚金）；两档互斥。 | `art319_penalty_tiers_iff`, `art319_penalty_tiers_negated_iff`, `art319_penalty_tiers_exclusive`, `art319_penalty_tiers_edges` |
| 第319条第1款基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；罚金不在本模型。 | `art319_basic_fixed_term_bounds_iff`, `art319_basic_fixed_term_bounds_negated_iff`, `art319_basic_fixed_term_bounds_edges` |
| 第319条第1款情节严重档有期徒刑幅度 | 三年以上十年以下为 36 至 120 个月（第99条“以上、以下”包括本数）；罚金不在本模型。 | `art319_aggravated_fixed_term_bounds_iff`, `art319_aggravated_fixed_term_bounds_negated_iff`, `art319_aggravated_fixed_term_bounds_edges` |
| 第319条第2款（单位犯罪） | 单位 ∧ 犯第1款之罪 → 对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第1款的规定处罚。 | `art319_unit_crime_iff`, `art319_unit_crime_negated_iff`, `art319_unit_crime_edges` |

**未纳入本模块。** “劳务输出、经贸往来或者其他名义”“弄虚作假”“出境证件”“为组织他人偷越国（边）境使用”“情节严重”“单位”“直接负责的主管人员和其他直接责任人员”的认定与罚金数额，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第319条第1款分基本档与情节严重档（两档互斥），法定刑仅设有期徒刑与罚金（无拘役、管制）；第2款为单位犯罪双罚制；有期徒刑月数依第45条与第99条核定（6–36、36–120）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FraudulentExitDocumentsCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FraudulentExitDocumentsCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第319条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-fraudulent-exit-documents.json`](../../../data/semantic_coverage/criminal-fraudulent-exit-documents.json)。
