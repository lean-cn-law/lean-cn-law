## 《刑法》第三十九条：管制期间应当遵守的规定

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三十九条：被判处管制的犯罪分子，在执行期间，应当遵守下列规定：（一）遵守法律、行政法规，服从监督；（二）未经执行机关批准，不得行使言论、出版、集会、结社、游行、示威自由的权利；（三）按照执行机关规定报告自己的活动情况；（四）遵守执行机关关于会客的规定；（五）离开所居住的市、县或者迁居，应当报经执行机关批准。对于被判处管制的犯罪分子，在劳动中应当同工同酬。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.PublicSurveillanceDutiesCrime` · 命名空间 `CnLaw.Semantics.CriminalPublicSurveillanceDuties`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第39条（管制期间五项义务） | 同时遵守第（一）至（五）项规定的 → 第39条要求获得满足。 | `art39_duties_iff`, `art39_duties_negated_iff`, `art39_duties_edges` |

**未纳入本模块。** “遵守法律、行政法规，服从监督”“未经执行机关批准不得行使……自由权利”“报告活动情况”“关于会客的规定”“离开所居住的市、县或者迁居报经批准”的认定，同工同酬（第二款），执行机关的具体机构，违反规定的后果与第38条管制期限，均由外部规范或事实核定。

**适用说明。** 第39条五项义务为合取（五要件）。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PublicSurveillanceDutiesCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PublicSurveillanceDutiesCrime.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第039条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-public-surveillance-duties.json`](../../../data/semantic_coverage/criminal-public-surveillance-duties.json)。
