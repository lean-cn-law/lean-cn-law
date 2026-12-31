## 《刑法》第一百八十五条之一：背信运用受托财产罪、违法运用资金罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百八十五条之一：商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他金融机构，违背受托义务，擅自运用客户资金或者其他委托、信托的财产，情节严重的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处三年以下有期徒刑或者拘役，并处三万元以上三十万元以下罚金；情节特别严重的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金。社会保障基金管理机构、住房公积金管理机构等公众资金管理机构，以及保险公司、保险资产管理公司、证券投资基金管理公司，违反国家规定运用资金的，对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.EntrustedPropertyMisappropriationCrime` · 命名空间 `CnLaw.Semantics.CriminalEntrustedPropertyMisappropriation`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第185条之一第一款（构成要件） | 所列金融机构 ∧ 违背受托义务 ∧ 擅自运用客户资金或者其他委托、信托的财产 → 构成要件成立。 | `art185_1_paragraph_one_elements_iff`, `art185_1_paragraph_one_elements_negated_iff`, `art185_1_paragraph_one_elements_edges` |
| 第185条之一第一款（两档法定刑） | 构成要件成立 ∧ 情节严重 ∧ 未达特别严重 → 三年以下有期徒刑或者拘役，并处三万元以上三十万元以下罚金；构成要件成立 ∧ 情节特别严重 → 三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金；两档互斥。 | `art185_1_paragraph_one_penalty_tiers_iff`, `art185_1_paragraph_one_penalty_tiers_negated_iff`, `art185_1_paragraph_one_penalty_tiers_exclusive`, `art185_1_paragraph_one_penalty_tiers_edges` |
| 第185条之一第一款有期徒刑幅度 | 基本档 6–36 个月；加重档 36–120 个月。 | `art185_1_basic_fixed_term_bounds_iff`, `art185_1_aggravated_fixed_term_bounds_iff`, 及各 `*_negated_iff`/`*_edges` |
| 第185条之一第一款罚金幅度 | 基本档 30,000–300,000 元；加重档 50,000–500,000 元。 | `art185_1_basic_fine_bounds_iff`, `art185_1_aggravated_fine_bounds_iff`, 及各 `*_negated_iff`/`*_edges` |
| 第185条之一第二款（构成要件） | 所列公众资金管理机构及金融机构 ∧ 违反国家规定运用资金 → 对其直接负责的主管人员和其他直接责任人员依照前款的规定处罚。 | `art185_1_paragraph_two_elements_iff`, `art185_1_paragraph_two_elements_negated_iff`, `art185_1_paragraph_two_elements_edges` |

**未纳入本模块。** “违背受托义务”“擅自运用”“情节严重”“情节特别严重”“违反国家规定运用资金”“直接负责的主管人员和其他直接责任人员”的认定与宣告刑裁量，单位罚金与拘役，均由外部规范或事实核定。

**适用说明。** 第185条之一第一款构成要件为三要件合取，两档法定刑互斥；有期徒刑月数依第45条与第99条核定（6–36、36–120）；罚金依第99条核定（30,000–300,000 元、50,000–500,000 元闭区间）；第二款构成要件为二要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EntrustedPropertyMisappropriationCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.EntrustedPropertyMisappropriationCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第185条之一.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-entrusted-property-misappropriation.json`](../../../data/semantic_coverage/criminal-entrusted-property-misappropriation.json)。
