## 《刑法》第一百八十五条：金融机构工作人员挪用资金

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百八十五条：商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他金融机构的工作人员利用职务上的便利，挪用本单位或者客户资金的，依照本法第二百七十二条的规定定罪处罚。国有商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他国有金融机构的工作人员和国有金融机构委派到前款规定中的非国有机构从事公务的人员有前款行为的，依照本法第三百八十四条的规定定罪处罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.FinancialFundsMisappropriationCrime` · 命名空间 `CnLaw.Semantics.CriminalFinancialFundsMisappropriation`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第185条第一款（构成要件） | 商业银行等金融机构的工作人员 ∧ 利用职务上的便利 ∧ 挪用本单位或者客户资金 → 依照第272条的规定定罪处罚。 | `art185_elements_iff`, `art185_elements_negated_iff`, `art185_elements_edges` |
| 第185条第二款（构成要件） | 国有金融机构的工作人员和国有金融机构委派到非国有机构从事公务的人员 ∧ 有前款行为 → 依照第384条的规定定罪处罚。 | `art185_paragraph_two_elements_iff`, `art185_paragraph_two_elements_negated_iff`, `art185_paragraph_two_elements_edges` |

**未纳入本模块。** “金融机构的工作人员”“利用职务上的便利”“挪用本单位或者客户资金”“委派到非国有机构从事公务的人员”的认定，第272条、第384条的定量标准与量刑，均由外部规范或事实核定。

**适用说明。** 第185条第一款构成要件为三要件合取，定罪处罚转致第272条；第二款构成要件为二要件合取，定罪处罚转致第384条。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FinancialFundsMisappropriationCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FinancialFundsMisappropriationCrime.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第185条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-financial-funds-misappropriation.json`](../../../data/semantic_coverage/criminal-financial-funds-misappropriation.json)。
