## 《刑法》第二百八十条：伪造、变造、买卖国家机关公文、证件、印章等罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百八十条（三款）：第1款伪造、变造、买卖或者盗窃、抢夺、毁灭国家机关的公文、证件、印章的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金；情节严重的，处三年以上十年以下有期徒刑，并处罚金。第2款伪造公司、企业、事业单位、人民团体的印章的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金。第3款伪造、变造、买卖居民身份证、护照、社会保障卡、驾驶证等依法可以用于证明身份的证件的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.StateOfficeDocumentSealForgeryCrime` · 命名空间 `CnLaw.Semantics.CriminalStateOfficeDocumentSealForgery`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第280条第1款（构成要件） | 伪造、变造、买卖 ∨ 盗窃、抢夺 ∨ 毁灭 国家机关的公文、证件、印章 → 构成要件成立；三组行为均不成立的方不成立。 | `art280_para1_elements_iff`, `art280_para1_elements_negated_iff`, `art280_para1_elements_edges` |
| 第280条第1款（两档法定刑） | 构成要件成立 ∧ 不属情节严重 → 基本档（三年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金）；构成要件成立 ∧ 情节严重 → 情节严重档（三年以上十年以下有期徒刑，并处罚金）；两档互斥。 | `art280_para1_penalty_tiers_iff`, `art280_para1_penalty_tiers_negated_iff`, `art280_para1_penalty_tiers_exclusive`, `art280_para1_penalty_tiers_edges` |
| 第280条第1款基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、剥夺政治权利与罚金不在本模型。 | `art280_para1_basic_fixed_term_bounds_iff`, `art280_para1_basic_fixed_term_bounds_negated_iff`, `art280_para1_basic_fixed_term_bounds_edges` |
| 第280条第1款情节严重档有期徒刑幅度 | 三年以上十年以下为 36 至 120 个月（第99条“以上、以下”包括本数）；罚金不在本模型。 | `art280_para1_aggravated_fixed_term_bounds_iff`, `art280_para1_aggravated_fixed_term_bounds_negated_iff`, `art280_para1_aggravated_fixed_term_bounds_edges` |
| 第280条第2款（构成要件） | 伪造公司 ∨ 企业 ∨ 事业单位 ∨ 人民团体的印章 → 构成要件成立；四类单位印章均未伪造的方不成立。 | `art280_para2_elements_iff`, `art280_para2_elements_negated_iff`, `art280_para2_elements_edges` |
| 第280条第2款有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、剥夺政治权利与罚金不在本模型。 | `art280_para2_fixed_term_bounds_iff`, `art280_para2_fixed_term_bounds_negated_iff`, `art280_para2_fixed_term_bounds_edges` |
| 第280条第3款（构成要件） | 伪造 ∨ 变造 ∨ 买卖 居民身份证、护照、社会保障卡、驾驶证等依法可以用于证明身份的证件 → 构成要件成立；三种行为均不成立的方不成立。 | `art280_para3_elements_iff`, `art280_para3_elements_negated_iff`, `art280_para3_elements_edges` |
| 第280条第3款（两档法定刑） | 构成要件成立 ∧ 不属情节严重 → 基本档（三年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金）；构成要件成立 ∧ 情节严重 → 情节严重档（三年以上七年以下有期徒刑，并处罚金）；两档互斥。 | `art280_para3_penalty_tiers_iff`, `art280_para3_penalty_tiers_negated_iff`, `art280_para3_penalty_tiers_exclusive`, `art280_para3_penalty_tiers_edges` |
| 第280条第3款基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、剥夺政治权利与罚金不在本模型。 | `art280_para3_basic_fixed_term_bounds_iff`, `art280_para3_basic_fixed_term_bounds_negated_iff`, `art280_para3_basic_fixed_term_bounds_edges` |
| 第280条第3款情节严重档有期徒刑幅度 | 三年以上七年以下为 36 至 84 个月（第99条“以上、以下”包括本数）；罚金不在本模型。 | `art280_para3_aggravated_fixed_term_bounds_iff`, `art280_para3_aggravated_fixed_term_bounds_negated_iff`, `art280_para3_aggravated_fixed_term_bounds_edges` |

**未纳入本模块。** “国家机关的公文、证件、印章”“公司、企业、事业单位、人民团体”“情节严重”“等依法可以用于证明身份的证件”的认定，自首立功、数罪并罚与宣告刑裁量，以及拘役、管制、剥夺政治权利与罚金的具体适用，均由外部规范或事实核定。

**适用说明。** 第280条三款分别建模：第1款与第3款分为基本档与情节严重档（两档互斥），第2款只有一档；有期徒刑月数依第45条与第99条核定（6–36、36–120、36–84）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.StateOfficeDocumentSealForgeryCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/StateOfficeDocumentSealForgeryCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第280条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-state-office-document-seal-forgery.json`](../../../data/semantic_coverage/criminal-state-office-document-seal-forgery.json)。
