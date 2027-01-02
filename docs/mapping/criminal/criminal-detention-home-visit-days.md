## 《刑法》第四十三条：拘役的执行与每月回家的天数

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四十三条：被判处拘役的犯罪分子，由公安机关就近执行。在执行期间，被判处拘役的犯罪分子每月可以回家一天至两天；参加劳动的，可以酌量发给报酬。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.DetentionHomeVisitDaysCrime` · 命名空间 `CnLaw.Semantics.CriminalDetentionHomeVisitDays`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第43条第二款（每月回家天数） | 被判处拘役的犯罪分子每月回家的天数须在 1 至 2 天之间（含本数）。 | `art43_home_visit_days_bounds_iff`, `art43_home_visit_days_bounds_negated_iff`, `art43_home_visit_days_bounds_edges` |

**未纳入本模块。** 是否准许回家（“可以”）的裁量、参加劳动酌量发给报酬、由公安机关就近执行的执行机关安排，以及第42条拘役期限与第44条刑期折抵，均由外部规范或事实核定。

**适用说明。** 第43条第二款“每月可以回家一天至两天”的天数区间为闭区间 [1, 2] 天（含本数）。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DetentionHomeVisitDaysCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DetentionHomeVisitDaysCrime.lean --check-downstream`（生成 8 个候选：8 有效、0 无效；拦截 8/8，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第043条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-detention-home-visit-days.json`](../../../data/semantic_coverage/criminal-detention-home-visit-days.json)。
