## 《刑法》第二十四条：犯罪中止

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二十四条：在犯罪过程中，自动放弃犯罪或者自动有效地防止犯罪结果发生的，是犯罪中止。对于中止犯，没有造成损害的，应当免除处罚；造成损害的，应当减轻处罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.VoluntaryDesistanceCrime` · 命名空间 `CnLaw.Semantics.CriminalVoluntaryDesistance`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第24条第一款（构成要件） | 在犯罪过程中 ∧ （自动放弃犯罪 ∨ 自动有效地防止犯罪结果发生） → 犯罪中止成立。 | `art24_elements_iff`, `art24_elements_negated_iff`, `art24_elements_edges` |
| 第24条第二款（处罚档次） | 犯罪中止成立 ∧ 没有造成损害 → 应当免除处罚；犯罪中止成立 ∧ 造成损害 → 应当减轻处罚；两档互斥。 | `art24_disposition_tiers_iff`, `art24_disposition_tiers_negated_iff`, `art24_disposition_tiers_exclusive`, `art24_disposition_tiers_edges` |

**未纳入本模块。** “在犯罪过程中”“自动放弃犯罪”“自动有效地防止犯罪结果发生”“造成损害”的认定，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。本条只涉及处罚原则（免除处罚、减轻处罚），不涉及有期徒刑月数。

**适用说明。** 第24条构成要件为“在犯罪过程中 ∧ （自动放弃犯罪 ∨ 自动有效地防止犯罪结果发生）”；处罚档次分“没有造成损害 → 应当免除处罚”与“造成损害 → 应当减轻处罚”（两档互斥）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.VoluntaryDesistanceCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/VoluntaryDesistanceCrime.lean --check-downstream`（生成 23 个候选：23 有效、0 无效；拦截 23/23，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第024条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-voluntary-desistance.json`](../../../data/semantic_coverage/criminal-voluntary-desistance.json)。
