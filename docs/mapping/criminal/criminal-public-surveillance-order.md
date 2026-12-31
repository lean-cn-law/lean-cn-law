## 《刑法》第三十八条：管制的期限、禁止令与社区矫正

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三十八条：管制的期限，为三个月以上二年以下。判处管制，可以根据犯罪情况，同时禁止犯罪分子在执行期间从事特定活动，进入特定区域、场所，接触特定的人。对判处管制的犯罪分子，依法实行社区矫正。违反第二款规定的禁止令的，由公安机关依照《中华人民共和国治安管理处罚法》的规定处罚。第九十九条“以上、以下、以内，包括本数”为期限幅度核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.PublicSurveillanceOrderCrime` · 命名空间 `CnLaw.Semantics.CriminalPublicSurveillanceOrder`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第38条第一款（管制期限） | 管制期限须在 3 至 24 个月之间（三个月以上二年以下，含本数，第99条）。 | `art38_term_bounds_iff`, `art38_term_bounds_negated_iff`, `art38_term_bounds_edges` |
| 第38条第二款（禁止令） | 判处管制 ∧ 根据犯罪情况 → 可以同时禁止从事特定活动，进入特定区域、场所，接触特定的人。 | `art38_prohibition_order_iff`, `art38_prohibition_order_negated_iff`, `art38_prohibition_order_edges` |
| 第38条第三款（社区矫正） | 对判处管制的犯罪分子 → 依法实行社区矫正。 | `art38_community_correction_iff`, `art38_community_correction_negated_iff`, `art38_community_correction_edges` |
| 第38条第四款（违反禁止令的处罚） | 违反第二款规定的禁止令 → 由公安机关依照《中华人民共和国治安管理处罚法》的规定处罚。 | `art38_prohibition_violation_penalty_iff`, `art38_prohibition_violation_penalty_negated_iff`, `art38_prohibition_violation_penalty_edges` |

**未纳入本模块。** “根据犯罪情况”“从事特定活动，进入特定区域、场所，接触特定的人”“违反第二款规定的禁止令”的认定，执行机关的分工，与治安管理处罚法的具体衔接，均由外部规范或事实核定。

**适用说明。** 第38条第一款期限幅度依第99条核定（3–24 个月）；第二款禁止令要件为二要件合取（“可以”的裁量）；第三、四款分别为单要件适用条件。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PublicSurveillanceOrderCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PublicSurveillanceOrderCrime.lean --check-downstream`（生成 23 个候选：23 有效、0 无效；拦截 23/23，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第038条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-public-surveillance-order.json`](../../../data/semantic_coverage/criminal-public-surveillance-order.json)。
