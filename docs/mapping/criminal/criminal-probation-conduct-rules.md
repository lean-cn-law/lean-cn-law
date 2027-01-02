## 《刑法》第七十五条：缓刑应遵守的规定

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第七十五条：被宣告缓刑的犯罪分子，应当遵守下列规定：（一）遵守法律、行政法规，服从监督；（二）按照考察机关的规定报告自己的活动情况；（三）遵守考察机关关于会客的规定；（四）离开所居住的市、县或者迁居，应当报经考察机关批准。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ProbationConductRulesCrime` · 命名空间 `CnLaw.Semantics.CriminalProbationConductRules`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第75条（缓刑应遵守的规定） | 同时遵守第（一）至（四）项规定的 → 第75条要求获得满足。 | `art75_conduct_rules_iff`, `art75_conduct_rules_negated_iff`, `art75_conduct_rules_edges` |

**未纳入本模块。** “遵守法律、行政法规，服从监督”“按照考察机关的规定报告自己的活动情况”“关于会客的规定”“离开所居住的市、县或者迁居，报经考察机关批准”的认定，违反规定的后果（第77条第二款撤销缓刑），均由外部规范或事实核定。

**适用说明。** 第75条四项规定为合取（四要件）。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ProbationConductRulesCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ProbationConductRulesCrime.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第075条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-probation-conduct-rules.json`](../../../data/semantic_coverage/criminal-probation-conduct-rules.json)。
