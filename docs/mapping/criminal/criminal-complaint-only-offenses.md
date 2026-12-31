## 《刑法》第九十八条：告诉才处理

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第九十八条：本法所称告诉才处理，是指被害人告诉才处理。如果被害人因受强制、威吓无法告诉的，人民检察院和被害人的近亲属也可以告诉。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ComplaintOnlyOffensesCrime` · 命名空间 `CnLaw.Semantics.CriminalComplaintOnlyOffenses`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第98条第一款（告诉才处理的两档划分） | 属于告诉才处理的犯罪 ∧ 被害人告诉 → 因被害人告诉而处理；属于告诉才处理的犯罪 ∧ 被害人未告诉 → 不因被害人告诉而处理；两档互斥。 | `art98_complaint_tiers_iff`, `art98_complaint_tiers_negated_iff`, `art98_complaint_tiers_exclusive`, `art98_complaint_tiers_edges` |
| 第98条第二款（其他告诉主体） | 被害人因受强制、威吓 ∧ 无法告诉 → 人民检察院和被害人的近亲属也可以告诉。 | `art98_alternative_complaint_iff`, `art98_alternative_complaint_negated_iff`, `art98_alternative_complaint_edges` |

**未纳入本模块。** “被害人告诉”“因受强制、威吓无法告诉”“人民检察院和被害人的近亲属”的认定，“也可以告诉”的裁量，均由外部规范或事实核定。

**适用说明。** 第98条第一款以“被害人告诉”划分“因告诉而处理”与“不因告诉而处理”两档（互斥）；第二款“也可以告诉”要件为二要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ComplaintOnlyOffensesCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ComplaintOnlyOffensesCrime.lean --check-downstream`（生成 19 个候选：19 有效、0 无效；拦截 19/19，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第098条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-complaint-only-offenses.json`](../../../data/semantic_coverage/criminal-complaint-only-offenses.json)。
