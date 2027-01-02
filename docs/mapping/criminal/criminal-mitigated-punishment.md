## 《刑法》第六十三条：减轻处罚

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第六十三条：犯罪分子具有本法规定的减轻处罚情节的，应当在法定刑以下判处刑罚；本法规定有数个量刑幅度的，应当在法定量刑幅度的下一个量刑幅度内判处刑罚。犯罪分子虽然不具有本法规定的减轻处罚情节，但是根据案件的特殊情况，经最高人民法院核准，也可以在法定刑以下判处刑罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.MitigatedPunishmentCrime` · 命名空间 `CnLaw.Semantics.CriminalMitigatedPunishment`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第63条第一款前半句（减轻处罚情节与法定刑以下） | 具有本法规定的减轻处罚情节 ∧ 在法定刑以下判处刑罚 → 要求满足。 | `art63_paragraph_one_below_range_iff`, `art63_paragraph_one_below_range_negated_iff`, `art63_paragraph_one_below_range_edges` |
| 第63条第一款后半句（数个量刑幅度时下一个幅度） | 具有本法规定的减轻处罚情节 ∧ 本法规定有数个量刑幅度 ∧ 在下一个量刑幅度内判处刑罚 → 要求满足。 | `art63_paragraph_one_next_range_iff`, `art63_paragraph_one_next_range_negated_iff`, `art63_paragraph_one_next_range_edges` |
| 第63条第二款（特殊情况经最高人民法院核准） | 不具有本法规定的减轻处罚情节 ∧ 根据案件的特殊情况 ∧ 经最高人民法院核准 → 也可以在法定刑以下判处刑罚。 | `art63_paragraph_two_approval_iff`, `art63_paragraph_two_approval_negated_iff`, `art63_paragraph_two_approval_edges` |

**未纳入本模块。** “本法规定的减轻处罚情节”“法定刑以下”“下一个量刑幅度”“案件的特殊情况”“最高人民法院核准”的认定，均由外部规范或事实核定。

**适用说明。** 第63条第一款前后半句各为二要件、三要件合取；第二款为三要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.MitigatedPunishmentCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/MitigatedPunishmentCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第063条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-mitigated-punishment.json`](../../../data/semantic_coverage/criminal-mitigated-punishment.json)。
