## 《专利法》第五十五条：公共健康目的下的药品强制许可与出口

《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）第五十五条：为了公共健康目的，对取得专利权的药品，国务院专利行政部门可以给予制造并将其出口到符合中华人民共和国参加的有关国际条约规定的国家或者地区的强制许可。

模块 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentPublicHealthCompulsoryLicense`，命名空间 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentPublicHealthCompulsoryLicense`。与既有 `PatentCompulsoryLicense` 等模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第55条 | 为公共健康目的 ∧ 针对取得专利权的药品时，国务院专利行政部门可以给予制造并出口至符合国际条约规定国家或地区的强制许可；前提不成立视为未触发。 | `art55_iff`, `art55_negated_iff`, `art55_edges` |

**未纳入本模块。** 公共健康目的、取得专利权药品及符合国际条约国家或地区的认定，由外部事实或有权解释核定；“可以”为授权性规范。

**适用说明。** 采用强克莱尼条件规范模型 `condition.not.or consequence`；模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentPublicHealthCompulsoryLicense`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentPublicHealthCompulsoryLicense.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_003/articles/第055条.md`；全国覆盖登记见 [`data/semantic_coverage/patent-public-health-compulsory-license.json`](../../../data/semantic_coverage/patent-public-health-compulsory-license.json)。
