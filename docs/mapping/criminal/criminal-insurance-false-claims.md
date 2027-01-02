## 《刑法》第一百八十三条：保险公司工作人员虚假理赔

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百八十三条：保险公司的工作人员利用职务上的便利，故意编造未曾发生的保险事故进行虚假理赔，骗取保险金归自己所有的，依照本法第二百七十一条的规定定罪处罚。国有保险公司工作人员和国有保险公司委派到非国有保险公司从事公务的人员有前款行为的，依照本法第三百八十二条、第三百八十三条的规定定罪处罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.InsuranceFalseClaimsCrime` · 命名空间 `CnLaw.Semantics.CriminalInsuranceFalseClaims`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第183条第一款（构成要件） | 保险公司的工作人员 ∧ 利用职务上的便利 ∧ 故意编造未曾发生的保险事故进行虚假理赔 ∧ 骗取保险金归自己所有 → 依照第271条的规定定罪处罚。 | `art183_elements_iff`, `art183_elements_negated_iff`, `art183_elements_edges` |
| 第183条第二款（构成要件） | 国有保险公司工作人员和国有保险公司委派到非国有保险公司从事公务的人员 ∧ 有前款行为 → 依照第382条、第383条的规定定罪处罚。 | `art183_paragraph_two_elements_iff`, `art183_paragraph_two_elements_negated_iff`, `art183_paragraph_two_elements_edges` |

**未纳入本模块。** “保险公司的工作人员”“利用职务上的便利”“故意编造未曾发生的保险事故进行虚假理赔”“骗取保险金归自己所有”“国有保险公司工作人员”“委派到非国有保险公司从事公务的人员”的认定，第271条、第382条、第383条的定量标准与量刑，均由外部规范或事实核定。

**适用说明。** 第183条第一款构成要件为四要件合取，定罪处罚转致第271条；第二款构成要件为二要件合取，定罪处罚转致第382条、第383条。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.InsuranceFalseClaimsCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/InsuranceFalseClaimsCrime.lean --check-downstream`（生成 20 个候选：20 有效、0 无效；拦截 20/20，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第183条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-insurance-false-claims.json`](../../../data/semantic_coverage/criminal-insurance-false-claims.json)。
