## 《刑法》第一百八十四条：金融机构工作人员受贿

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百八十四条：银行或者其他金融机构的工作人员在金融业务活动中索取他人财物或者非法收受他人财物，为他人谋取利益的，或者违反国家规定，收受各种名义的回扣、手续费，归个人所有的，依照本法第一百六十三条的规定定罪处罚。国有金融机构工作人员和国有金融机构委派到非国有金融机构从事公务的人员有前款行为的，依照本法第三百八十五条、第三百八十六条的规定定罪处罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.FinancialBriberyReferralCrime` · 命名空间 `CnLaw.Semantics.CriminalFinancialBriberyReferral`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第184条第一款（构成要件） | 银行或者其他金融机构的工作人员 ∧ 在金融业务活动中 ∧ 实施索取、非法收受他人财物为他人谋取利益或者违反国家规定收受回扣、手续费归个人所有行为的 → 依照第163条的规定定罪处罚。 | `art184_elements_iff`, `art184_elements_negated_iff`, `art184_elements_edges` |
| 第184条第二款（构成要件） | 国有金融机构工作人员和国有金融机构委派到非国有金融机构从事公务的人员 ∧ 有前款行为 → 依照第385条、第386条的规定定罪处罚。 | `art184_paragraph_two_elements_iff`, `art184_paragraph_two_elements_negated_iff`, `art184_paragraph_two_elements_edges` |

**未纳入本模块。** “银行或者其他金融机构的工作人员”“金融业务活动”“索取/非法收受财物，为他人谋取利益”“收受回扣、手续费，归个人所有”“委派到非国有金融机构从事公务的人员”的认定，第163条、第385条、第386条的定量标准与量刑，均由外部规范或事实核定。

**适用说明。** 第184条第一款构成要件为三要件合取（第三要件聚合条文明列的行为方式），定罪处罚转致第163条；第二款构成要件为二要件合取，定罪处罚转致第385条、第386条。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FinancialBriberyReferralCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FinancialBriberyReferralCrime.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第184条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-financial-bribery-referral.json`](../../../data/semantic_coverage/criminal-financial-bribery-referral.json)。
