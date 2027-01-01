## 《刑法》第一百八十五条之一：背信运用受托财产罪、违法运用资金罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百八十五条之一：商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他金融机构，违背受托义务，擅自运用客户资金或者其他委托、信托的财产，情节严重的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处三年以下有期徒刑或者拘役，并处三万元以上三十万元以下罚金；情节特别严重的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金。社会保障基金管理机构、住房公积金管理机构等公众资金管理机构，以及保险公司、保险资产管理公司、证券投资基金管理公司，违反国家规定运用资金的，对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.EntrustedPropertyMisappropriationCrime` · 命名空间 `CnLaw.Semantics.CriminalEntrustedPropertyMisappropriation`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第185条之一第一款（构成要件） | 所列金融机构违背受托义务，擅自运用客户资金或其他委托、信托财产，且情节至少达到严重程度，四项同时成立。 | `art185_1_paragraph_one_elements_iff`, `art185_1_paragraph_one_elements_negated_iff`, `art185_1_paragraph_one_elements_edges` |
| 第185条之一第一款（两档法定刑） | 相应款要件成立后，未达特别严重适用基本档，特别严重适用加重档。两档互斥，均对责任人员并处罚金。 | `art185_1_paragraph_one_penalty_tiers_iff`, `art185_1_paragraph_one_penalty_tiers_negated_iff`, `art185_1_paragraph_one_penalty_tiers_exclusive`, `art185_1_paragraph_one_penalty_tiers_edges` |
| 第185条之一第一款有期徒刑幅度 | 通常单罪有期徒刑基本档为 6–36 个月，加重档为 36–120 个月。基本档还可选择拘役。 | `art185_1_basic_fixed_term_bounds_iff`, `art185_1_basic_fixed_term_bounds_negated_iff`, `art185_1_basic_fixed_term_bounds_edges`, `art185_1_aggravated_fixed_term_bounds_iff`, `art185_1_aggravated_fixed_term_bounds_negated_iff`, `art185_1_aggravated_fixed_term_bounds_edges` |
| 第185条之一第一款罚金幅度 | 个人罚金以整数分输入，每元 100 分。基本档为 3,000,000–30,000,000 分，加重档为 5,000,000–50,000,000 分，均含端点。 | `art185_1_basic_fine_bounds_iff`, `art185_1_basic_fine_bounds_negated_iff`, `art185_1_basic_fine_bounds_edges`, `art185_1_aggravated_fine_bounds_iff`, `art185_1_aggravated_fine_bounds_negated_iff`, `art185_1_aggravated_fine_bounds_edges` |
| 第185条之一第二款（构成要件） | 所列机构违反国家规定运用资金，按本模型采纳的转引解释，还须情节至少达到严重程度。只对责任人员适用前款两档。 | `art185_1_paragraph_two_elements_iff`, `art185_1_paragraph_two_elements_negated_iff`, `art185_1_paragraph_two_elements_edges` |

第一款对单位判处罚金，也处罚直接负责的主管人员和其他直接责任人员。第二款只把责任人员的处罚转引至第一款，没有规定对单位判处罚金。下列罚金数额均指个人罚金。

第一款明列“情节严重”。第二款未重复这一表述，模型将“依照前款的规定处罚”理解为也须达到严重程度。这一解释留待法学复核。两款都把严重程度作为外部判断，达到特别严重也属于已达到严重程度。

各款任一必要条件被否定时，该款要件被否定。没有否定项但有待核项时，要件待核。两款的要件结果分别与“情节特别严重”的判断一起输入 `art185_1ParagraphOnePenaltyTiers`。当要件被否定时，两档均被排除。要件成立但特别严重程度待核时，两档均待核。

有期徒刑区间适用于通常单罪情形，不处理第四十五条但书。三十六个月是两个闭区间的共同端点，不决定档次。拘役期限、具体量刑和单位罚金金额由外部核定。

每个模型都有成立和否定的充要条件。其余情形待核。

`lake build CnLaw.Semantics.Criminal.GeneralProvisions.EntrustedPropertyMisappropriationCrime`

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第185条之一.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-entrusted-property-misappropriation.json`](../../../data/semantic_coverage/criminal-entrusted-property-misappropriation.json)。
