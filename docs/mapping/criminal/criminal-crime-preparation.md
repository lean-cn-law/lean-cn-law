## 《刑法》第二十二条：犯罪预备

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二十二条：为了犯罪，准备工具、制造条件的，是犯罪预备。对于预备犯，可以比照既遂犯从轻、减轻处罚或者免除处罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.CrimePreparationCrime` · 命名空间 `CnLaw.Semantics.CriminalCrimePreparation`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第22条第一款（构成要件） | 为了犯罪 ∧ （准备工具 ∨ 制造条件） → 犯罪预备成立。 | `art22_preparation_iff`, `art22_preparation_negated_iff`, `art22_preparation_edges` |

**未纳入本模块。** “为了犯罪”“准备工具”“制造条件”的认定，第二款“比照既遂犯从轻、减轻处罚或者免除处罚”的从宽裁量，预备与未遂、中止的界分，均由外部规范或事实核定。

**适用说明。** 第22条第一款构成要件为“为了犯罪 ∧ （准备工具 ∨ 制造条件）”。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CrimePreparationCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CrimePreparationCrime.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第022条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-crime-preparation.json`](../../../data/semantic_coverage/criminal-crime-preparation.json)。
