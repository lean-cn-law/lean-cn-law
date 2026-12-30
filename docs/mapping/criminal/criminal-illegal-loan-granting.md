## 《刑法》第一百八十六条：违法发放贷款罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百八十六条：第一款，银行或者其他金融机构的工作人员违反国家规定发放贷款，数额巨大或者造成重大损失的，处五年以下有期徒刑或者拘役，并处一万元以上十万元以下罚金；数额特别巨大或者造成特别重大损失的，处五年以上有期徒刑，并处二万元以上二十万元以下罚金。第二款，银行或者其他金融机构的工作人员违反国家规定，向关系人发放贷款的，依照前款的规定从重处罚。第三款，单位犯前两款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前两款的规定处罚。第四款，关系人的范围，依照《中华人民共和国商业银行法》和有关金融法规确定。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数与罚金区间核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.IllegalLoanGrantingCrime` · 命名空间 `CnLaw.Semantics.CriminalIllegalLoanGranting`。与同节其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百八十六条第一款（构成要件） | 银行或者其他金融机构的工作人员 ∧ 违反国家规定 ∧ 发放贷款 ∧ （数额巨大 ∨ 造成重大损失） → 构成要件成立；主体、违规、发放贷款行为或数额巨大/造成重大损失任一要件不成立的不成立。 | `art186_elements_iff`, `art186_elements_negated_iff`, `art186_elements_edges` |
| 第一百八十六条第一款（两档法定刑） | 构成要件成立 ∧ 数额特别巨大否定 ∧ 造成特别重大损失否定 → 基本档（五年以下有期徒刑或者拘役，并处一万元以上十万元以下罚金）；构成要件成立 ∧ （数额特别巨大 ∨ 造成特别重大损失） → 加重档（五年以上有期徒刑，并处二万元以上二十万元以下罚金）；两档互斥。 | `art186_penalty_tiers_iff`, `art186_penalty_tiers_negated_iff`, `art186_penalty_tiers_exclusive`, `art186_penalty_tiers_edges` |
| 基本档有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。 | `art186_basic_fixed_term_bounds_iff`, `art186_basic_fixed_term_bounds_negated_iff`, `art186_basic_fixed_term_bounds_edges` |
| 加重档有期徒刑幅度 | 五年以上有期徒刑部分为 60 至 180 个月（第99条“以上”包括本数、第45条十五年上限）；罚金不在本模型。 | `art186_aggravated_fixed_term_bounds_iff`, `art186_aggravated_fixed_term_bounds_negated_iff`, `art186_aggravated_fixed_term_bounds_edges` |
| 基本档罚金区间 | 一万元以上十万元以下：1_000_000 ≤ 罚金 ≤ 10_000_000 分（含本数）。 | `art186_basic_fine_range_iff`, `art186_basic_fine_range_negated_iff`, `art186_basic_fine_range_edges` |
| 加重档罚金区间 | 二万元以上二十万元以下：2_000_000 ≤ 罚金 ≤ 20_000_000 分（含本数）。 | `art186_aggravated_fine_range_iff`, `art186_aggravated_fine_range_negated_iff`, `art186_aggravated_fine_range_edges` |
| 第一百八十六条第二款（向关系人发放贷款的从重处罚） | 银行或者其他金融机构的工作人员 ∧ 违反国家规定 ∧ 向关系人发放贷款 → 第186条第2款成立，依照第1款的规定从重处罚；关系人的范围依第186条第4款由《商业银行法》和有关金融法规确定。 | `art186_related_party_loan_iff`, `art186_related_party_loan_negated_iff`, `art186_related_party_loan_edges` |
| 第一百八十六条第三款（单位犯罪） | 单位 ∧ （犯第186条第1款罪 ∨ 犯第186条第2款罪） → 第186条第3款成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员依照前两款的规定处罚。 | `art186_unit_crime_iff`, `art186_unit_crime_negated_iff`, `art186_unit_crime_edges` |

**未纳入本模块。** “银行或者其他金融机构的工作人员”“违反国家规定”“发放贷款”“数额巨大”“造成重大损失”“数额特别巨大”“造成特别重大损失”“向关系人发放贷款”“关系人”“单位”“直接负责的主管人员和其他直接责任人员”的认定（含具体数额与损失标准），拘役、罚金数额的裁量、从重处罚的具体幅度、对单位判处罚金的幅度、自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第186条第1款构成要件为“银行或者其他金融机构的工作人员 ∧ 违反国家规定 ∧ 发放贷款 ∧ （数额巨大 ∨ 造成重大损失）”；两档法定刑按“数额特别巨大 ∨ 造成特别重大损失”排他划分；基本档有期徒刑 6–60 个月、加重档 60–180 个月（第45条、第99条）；基本档罚金 1_000_000–10_000_000 分、加重档罚金 2_000_000–20_000_000 分；第2款从重处罚的适用条件为工作人员 ∧ 违反国家规定 ∧ 向关系人发放贷款；第3款为单位犯罪双罚转致；第4款关系人范围留待《商业银行法》和有关金融法规确定。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；两档法定刑另证互斥。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IllegalLoanGrantingCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IllegalLoanGrantingCrime.lean --check-downstream`（结果见专题）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第186条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-illegal-loan-granting.json`](../../../data/semantic_coverage/criminal-illegal-loan-granting.json)。
