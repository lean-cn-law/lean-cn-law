## 《刑法》第三百四十二条之一：破坏自然保护地罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百四十二条之一：违反自然保护地管理法规，在国家公园、国家级自然保护区进行开垦、开发活动或者修建建筑物，造成严重后果或者有其他恶劣情节的，处五年以下有期徒刑或者拘役，并处或者单处罚金。有前款行为，同时构成其他犯罪的，依照处罚较重的规定定罪处罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ProtectedAreasCrime` · 命名空间 `CnLaw.Semantics.CriminalProtectedAreas`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第342条之一第一款（构成要件） | 违反自然保护地管理法规 ∧ 在国家公园、国家级自然保护区进行开垦、开发活动或者修建建筑物 ∧ 造成严重后果或者有其他恶劣情节 → 构成要件成立。 | `art342_1_elements_iff`, `art342_1_elements_negated_iff`, `art342_1_elements_edges` |
| 第342条之一第一款有期徒刑幅度 | 五年以下 = 6–60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art342_1_fixed_term_bounds_iff`, `art342_1_fixed_term_bounds_negated_iff`, `art342_1_fixed_term_bounds_edges` |
| 第342条之一第二款（竞合从一重） | 有前款行为 ∧ 同时构成其他犯罪 → 依照处罚较重的规定定罪处罚。 | `art342_1_concurrence_iff`, `art342_1_concurrence_negated_iff`, `art342_1_concurrence_edges` |

**未纳入本模块。** “违反自然保护地管理法规”“国家公园、国家级自然保护区”“开垦、开发活动或者修建建筑物”“造成严重后果或者有其他恶劣情节”“处罚较重”的认定与宣告刑裁量，拘役，均由外部规范或事实核定。

**适用说明。** 第342条之一第一款构成要件为三要件合取；有期徒刑月数依第45条与第99条核定（6–60）；第二款为竞合从一重的二要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ProtectedAreasCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.ProtectedAreasCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第342条之一.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-protected-areas.json`](../../../data/semantic_coverage/criminal-protected-areas.json)。
