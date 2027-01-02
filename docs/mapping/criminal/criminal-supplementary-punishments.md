## 《刑法》第三十四条：附加刑的种类

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三十四条：附加刑的种类如下：（一）罚金；（二）剥夺政治权利；（三）没收财产。附加刑也可以独立适用。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.SupplementaryPunishmentsCrime` · 命名空间 `CnLaw.Semantics.CriminalSupplementaryPunishments`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第34条（附加刑种类） | 属于罚金、剥夺政治权利、没收财产之一的 → 属于附加刑。 | `art34_supplementary_punishments_iff`, `art34_supplementary_punishments_negated_iff`, `art34_supplementary_punishments_edges` |

**未纳入本模块。** “罚金”“剥夺政治权利”“没收财产”的认定，附加刑可以独立适用的规定，第35条对犯罪的外国人驱逐出境的规定，各附加刑的适用条件与幅度，均由外部规范或事实核定。

**适用说明。** 第34条附加刑为三种种类择一（or）。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SupplementaryPunishmentsCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SupplementaryPunishmentsCrime.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第034条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-supplementary-punishments.json`](../../../data/semantic_coverage/criminal-supplementary-punishments.json)。
