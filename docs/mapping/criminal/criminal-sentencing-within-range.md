## 《刑法》第六十二条：从重处罚、从轻处罚在法定刑限度以内判处

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第六十二条：犯罪分子具有本法规定的从重处罚、从轻处罚情节的，应当在法定刑的限度以内判处刑罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.SentencingWithinRangeCrime` · 命名空间 `CnLaw.Semantics.CriminalSentencingWithinRange`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第62条（从重、从轻在法定刑限度以内） | 具有本法规定的从重处罚、从轻处罚情节 ∧ 在法定刑的限度以内判处刑罚 → 第62条的要求获得满足。 | `art62_sentencing_within_range_iff`, `art62_sentencing_within_range_negated_iff`, `art62_sentencing_within_range_edges` |

**未纳入本模块。** “本法规定的从重处罚、从轻处罚情节”的具体范围与“法定刑的限度”的具体幅度，第63条减轻处罚与第61条量刑根据，均由外部规范或事实核定。

**适用说明。** 第62条要件为二要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SentencingWithinRangeCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SentencingWithinRangeCrime.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第062条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-sentencing-within-range.json`](../../../data/semantic_coverage/criminal-sentencing-within-range.json)。
