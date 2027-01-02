## 《刑法》第三百六十二条：为违法犯罪分子通风报信

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百六十二条：旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员，在公安机关查处卖淫、嫖娼活动时，为违法犯罪分子通风报信，情节严重的，依照本法第三百一十条的规定定罪处罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.TippingOffOffendersCrime` · 命名空间 `CnLaw.Semantics.CriminalTippingOffOffenders`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第362条（为违法犯罪分子通风报信） | 旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员 ∧ 在公安机关查处卖淫、嫖娼活动时 ∧ 为违法犯罪分子通风报信 ∧ 情节严重 → 依照第310条的规定定罪处罚。 | `art362_elements_iff`, `art362_elements_negated_iff`, `art362_elements_edges` |

**未纳入本模块。** “旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员”“在公安机关查处卖淫、嫖娼活动时”“通风报信”“情节严重”的认定，第310条的构成要件与量刑，均由外部规范或事实核定。

**适用说明。** 第362条构成要件为四要件合取，转致第310条（窝藏、包庇罪）。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TippingOffOffendersCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TippingOffOffendersCrime.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第362条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-tipping-off-offenders.json`](../../../data/semantic_coverage/criminal-tipping-off-offenders.json)。
