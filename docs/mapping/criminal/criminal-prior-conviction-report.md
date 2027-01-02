## 《刑法》第一百条：前科报告义务

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百条：依法受过刑事处罚的人，在入伍、就业的时候，应当如实向有关单位报告自己曾受过刑事处罚，不得隐瞒。犯罪的时候不满十八周岁被判处五年有期徒刑以下刑罚的人，免除前款规定的报告义务。第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.PriorConvictionReportCrime` · 命名空间 `CnLaw.Semantics.CriminalPriorConvictionReport`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第100条第一款（报告义务） | 依法受过刑事处罚 ∧ 在入伍、就业的时候 → 前科报告义务成立。 | `art100_report_obligation_iff`, `art100_report_obligation_negated_iff`, `art100_report_obligation_edges` |
| 第100条第二款（免除报告义务） | 犯罪的时候不满十八周岁 ∧ 被判处五年有期徒刑以下刑罚 → 免除前款规定的报告义务。 | `art100_report_exemption_iff`, `art100_report_exemption_negated_iff`, `art100_report_exemption_edges` |
| 第100条第二款年龄阈值 | 犯罪时年龄 < 18 周岁 → 不满十八周岁；年龄 ≥ 18 周岁 → 不属于。 | `art100_age_threshold_iff`, `art100_age_threshold_negated_iff`, `art100_age_threshold_edges` |
| 第100条第二款刑期阈值 | 有期徒刑月数 ≤ 60（五年以下，含本数，第99条）→ 属于“五年有期徒刑以下刑罚”；> 60 个月 → 不属于。 | `art100_sentence_threshold_iff`, `art100_sentence_threshold_negated_iff`, `art100_sentence_threshold_edges` |

**未纳入本模块。** “依法受过刑事处罚”“入伍、就业”“如实报告”“不得隐瞒”“有关单位”的认定与违反义务的后果，犯罪时不满十八周岁以外的年龄计算问题，其他刑种是否属于“五年有期徒刑以下刑罚”的数值刻画，均由外部规范或事实核定。

**适用说明。** 第100条第一款义务要件为二要件合取；第二款免除要件为二要件合取，并数值化“不满十八周岁”（年龄 < 18）与“五年有期徒刑以下”（有期徒刑月数 ≤ 60）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PriorConvictionReportCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PriorConvictionReportCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第100条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-prior-conviction-report.json`](../../../data/semantic_coverage/criminal-prior-conviction-report.json)。
