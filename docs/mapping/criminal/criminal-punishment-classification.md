## 《刑法》第三十二条：刑罚分为主刑和附加刑

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三十二条：刑罚分为主刑和附加刑。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.PunishmentClassificationCrime` · 命名空间 `CnLaw.Semantics.CriminalPunishmentClassification`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第32条（刑罚分为主刑和附加刑） | 属于主刑或者属于附加刑 → 第32条刑罚分类成立。 | `art32_classification_iff`, `art32_classification_negated_iff`, `art32_classification_edges` |

**未纳入本模块。** “属于主刑”“属于附加刑”的认定（第33条、第34条），均由外部规范或事实核定。

**适用说明。** 第32条以“或者”刻画主刑与附加刑的二分（任一成立即成立，二者均否定才否定）。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PunishmentClassificationCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PunishmentClassificationCrime.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第032条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-punishment-classification.json`](../../../data/semantic_coverage/criminal-punishment-classification.json)。
