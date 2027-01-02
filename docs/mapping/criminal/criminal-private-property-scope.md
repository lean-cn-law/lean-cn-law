## 《刑法》第九十二条：公民私人所有的财产的范围

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第九十二条：本法所称公民私人所有的财产，是指下列财产：（一）公民的合法收入、储蓄、房屋和其他生活资料；（二）依法归个人、家庭所有的生产资料；（三）个体户和私营企业的合法财产；（四）依法归个人所有的股份、股票、债券和其他财产。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.PrivatePropertyScopeCrime` · 命名空间 `CnLaw.Semantics.CriminalPrivatePropertyScope`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第92条（私人财产范围） | 属于第（一）至（四）项财产之一 → 属于公民私人所有的财产。 | `art92_private_property_iff`, `art92_private_property_negated_iff`, `art92_private_property_edges` |

**未纳入本模块。** “合法收入、储蓄、房屋和其他生活资料”“依法归个人、家庭所有的生产资料”“个体户和私营企业的合法财产”“依法归个人所有的股份、股票、债券和其他财产”的认定，具体财产归属的事实判断，第91条公共财产范围，均由外部规范或事实核定。

**适用说明。** 第92条公民私人所有财产为四类择一（or）。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PrivatePropertyScopeCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PrivatePropertyScopeCrime.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第092条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-private-property-scope.json`](../../../data/semantic_coverage/criminal-private-property-scope.json)。
