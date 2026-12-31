## 《刑法》第二十三条：犯罪未遂

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二十三条：已经着手实行犯罪，由于犯罪分子意志以外的原因而未得逞的，是犯罪未遂。对于未遂犯，可以比照既遂犯从轻或者减轻处罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.CrimeAttemptCrime` · 命名空间 `CnLaw.Semantics.CriminalCrimeAttempt`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第23条第一款（构成要件） | 已经着手实行犯罪 ∧ 未得逞 ∧ 由于犯罪分子意志以外的原因 → 犯罪未遂成立。 | `art23_attempt_iff`, `art23_attempt_negated_iff`, `art23_attempt_edges` |

**未纳入本模块。** “已经着手实行犯罪”“未得逞”“意志以外的原因”的认定，第二款“比照既遂犯从轻或者减轻处罚”的从宽裁量，未遂与预备、中止的界分，均由外部规范或事实核定。

**适用说明。** 第23条第一款构成要件为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CrimeAttemptCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CrimeAttemptCrime.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第023条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-crime-attempt.json`](../../../data/semantic_coverage/criminal-crime-attempt.json)。
