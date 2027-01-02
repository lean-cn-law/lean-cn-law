## 《刑法》第四百五十二条：附则（施行日期与附件所列决定的废止、保留）

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百五十二条：本法自1997年10月1日起施行。列于本法附件一的全国人民代表大会常务委员会制定的条例、补充规定和决定，已纳入本法或者已不适用，自本法施行之日起，予以废止。列于本法附件二的全国人民代表大会常务委员会制定的补充规定和决定予以保留。其中，有关行政处罚和行政措施的规定继续有效；有关刑事责任的规定已纳入本法，自本法施行之日起，适用本法规定。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.SupplementaryProvisionsCrime` · 命名空间 `CnLaw.Semantics.CriminalSupplementaryProvisions`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第452条第二款（附件一决定废止） | 列于本法附件一 ∧ 已纳入本法或者已不适用 → 自本法施行之日起予以废止。 | `art452_attachment_one_repeal_iff`, `art452_attachment_one_repeal_negated_iff`, `art452_attachment_one_repeal_edges` |
| 第452条第三款（附件二决定保留） | 列于本法附件二 → 予以保留。 | `art452_attachment_two_retention_iff`, `art452_attachment_two_retention_negated_iff`, `art452_attachment_two_retention_edges` |
| 第452条第三款（行政处罚和行政措施规定继续有效） | 列于本法附件二 ∧ 有关行政处罚和行政措施的规定 → 继续有效。 | `art452_attachment_two_administrative_iff`, `art452_attachment_two_administrative_negated_iff`, `art452_attachment_two_administrative_edges` |
| 第452条第三款（刑事责任规定适用本法） | 列于本法附件二 ∧ 有关刑事责任的规定已纳入本法 → 自本法施行之日起适用本法规定。 | `art452_attachment_two_criminal_iff`, `art452_attachment_two_criminal_negated_iff`, `art452_attachment_two_criminal_edges` |

**未纳入本模块。** 施行日期“自1997年10月1日起施行”为确定日期事实，无输入条件，不建模；“附件一/附件二所列决定”的具体清单、“已纳入本法或者已不适用”“有关行政处罚和行政措施”“有关刑事责任”的认定，均由外部规范或事实核定。

**适用说明。** 第452条第二款、第三款各为二要件合取；附件二决定保留为单要件适用对象。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SupplementaryProvisionsCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.SupplementaryProvisionsCrime.lean --check-downstream`（生成 20 个候选：20 有效、0 无效；拦截 20/20，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第452条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-supplementary-provisions.json`](../../../data/semantic_coverage/criminal-supplementary-provisions.json)。
