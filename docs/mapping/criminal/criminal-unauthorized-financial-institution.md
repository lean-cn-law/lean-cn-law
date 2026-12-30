## 《刑法》第一百七十四条：擅自设立金融机构罪与伪造、变造、转让金融机构经营许可证、批准文件罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百七十四条：第一款，未经国家有关主管部门批准，擅自设立商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他金融机构的，处三年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金；情节严重的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金。第二款，伪造、变造、转让上述金融机构的经营许可证或者批准文件的，依照前款的规定处罚。第三款，单位犯前两款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第一款的规定处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数与罚金区间核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.UnauthorizedFinancialInstitutionCrime` · 命名空间 `CnLaw.Semantics.CriminalUnauthorizedFinancialInstitution`。与同节其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百七十四条第一款（构成要件） | 未经国家有关主管部门批准 ∧ 擅自设立金融机构 → 构成要件成立；任一要件不成立的不成立。 | `art174_elements_iff`, `art174_elements_negated_iff`, `art174_elements_edges` |
| 第一百七十四条第二款（构成要件） | 伪造 ∨ 变造 ∨ 转让金融机构经营许可证或者批准文件（三值强 Kleene 析取：任一项成立即成立，三项均否定方为否定，其余为未定）→ 第2款构成要件成立，并依照前款的规定处罚。 | `art174_any_license_conduct_established_iff`, `art174_any_license_conduct_negated_iff`, `art174_para2_elements_iff`, `art174_para2_elements_negated_iff`, `art174_para2_elements_edges` |
| 第一百七十四条（两档法定刑） | 第1款或第2款构成要件成立（三值强 Kleene 析取）∧ 情节严重否定 → 基本档（三年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金）；责任基础成立 ∧ 情节严重成立 → 加重档（三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金）；两档互斥。 | `art174_penalty_tiers_iff`, `art174_penalty_tiers_negated_iff`, `art174_penalty_tiers_exclusive`, `art174_penalty_tiers_edges` |
| 基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。 | `art174_basic_fixed_term_bounds_iff`, `art174_basic_fixed_term_bounds_negated_iff`, `art174_basic_fixed_term_bounds_edges` |
| 加重档有期徒刑幅度 | 情节严重“三年以上十年以下”为 36 至 120 个月（第99条“以上”“以下”包括本数）；罚金不在本模型。 | `art174_aggravated_fixed_term_bounds_iff`, `art174_aggravated_fixed_term_bounds_negated_iff`, `art174_aggravated_fixed_term_bounds_edges` |
| 基本档罚金幅度 | 二万元以上二十万元以下为 2_000_000 至 20_000_000 分（含本数）；“并处或者单处”的具体适用不在本模型。 | `art174_basic_fine_range_iff`, `art174_basic_fine_range_negated_iff`, `art174_basic_fine_range_edges` |
| 加重档罚金幅度 | 五万元以上五十万元以下为 5_000_000 至 50_000_000 分（含本数）。 | `art174_aggravated_fine_range_iff`, `art174_aggravated_fine_range_negated_iff`, `art174_aggravated_fine_range_edges` |
| 第一百七十四条第三款（单位犯罪） | 单位 ∧ 犯前两款罪之一 → 对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员依照第一款的规定处罚。 | `art174_unit_crime_iff`, `art174_unit_crime_negated_iff`, `art174_unit_crime_edges` |

**未纳入本模块。** “未经国家有关主管部门批准”“擅自设立”“金融机构”（包括列举中“其他金融机构”的具体范围）“伪造”“变造”“转让”“经营许可证或者批准文件”“情节严重”“单位”“直接负责的主管人员和其他直接责任人员”的认定，罚金数额的裁量，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第174条第1款构成要件为“未经国家有关主管部门批准 ∧ 擅自设立金融机构”；第2款构成要件为“伪造 ∨ 变造 ∨ 转让金融机构经营许可证或者批准文件”（三值强 Kleene 析取），并依前款的规定处罚，故与第1款共同进入同一两档法定刑；两档法定刑按情节严重成立与否排他划分；有期徒刑月数依第45条与第99条核定（6–36、36–120）；两档罚金依次为二万元以上二十万元以下、五万元以上五十万元以下；第3款为单位犯罪的双罚制转致。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；两档法定刑另证互斥。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.UnauthorizedFinancialInstitutionCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/UnauthorizedFinancialInstitutionCrime.lean --check-downstream`（结果见专题）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第174条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-unauthorized-financial-institution.json`](../../../data/semantic_coverage/criminal-unauthorized-financial-institution.json)。
