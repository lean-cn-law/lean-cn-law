## 《刑法》第四十二条：拘役的期限

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四十二条：拘役的期限，为一个月以上六个月以下。第九十九条“以上、以下、以内，包括本数”为区间闭合的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.DetentionTermBoundsCrime` · 命名空间 `CnLaw.Semantics.CriminalDetentionTermBounds`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第42条（拘役期限） | 拘役期限月数须在 1 至 6 个月之间（含本数，第99条）。 | `art42_detention_term_bounds_iff`, `art42_detention_term_bounds_negated_iff`, `art42_detention_term_bounds_edges` |

**未纳入本模块。** 具体拘役期限的宣告与折抵计算，拘役的执行方式（第43条）、刑期折抵（第44条）与数罪并罚时的拘役期限（第69条），均由外部规范或事实核定。

**适用说明。** 第42条拘役期限为闭区间 [1, 6] 个月（第99条“以上、以下”包括本数）。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DetentionTermBoundsCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DetentionTermBoundsCrime.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第042条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-detention-term-bounds.json`](../../../data/semantic_coverage/criminal-detention-term-bounds.json)。
