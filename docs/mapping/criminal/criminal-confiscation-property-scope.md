## 《刑法》第五十九条：没收财产的范围与禁止

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第五十九条：没收财产是没收犯罪分子个人所有财产的一部或者全部。没收全部财产的，应当对犯罪分子个人及其扶养的家属保留必需的生活费用。在判处没收财产的时候，不得没收属于犯罪分子家属所有或者应有的财产。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ConfiscationPropertyScopeCrime` · 命名空间 `CnLaw.Semantics.CriminalConfiscationPropertyScope`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第59条第一款前段（没收范围） | 没收犯罪分子个人所有财产的一部 ∨ 没收犯罪分子个人所有财产的全部 → 属于没收财产的范围。 | `art59_confiscation_scope_iff`, `art59_confiscation_scope_negated_iff`, `art59_confiscation_scope_edges` |
| 第59条第一款后段（保留生活费用） | 没收全部财产 ∧ 未对犯罪分子个人及其扶养的家属保留必需的生活费用 → 违反保留义务。 | `art59_retention_violation_iff`, `art59_retention_violation_negated_iff`, `art59_retention_violation_edges` |
| 第59条第二款（禁止没收家属财产） | 在判处没收财产的时候 ∧ 没收属于犯罪分子家属所有或者应有的财产 → 违反禁止性规定。 | `art59_family_property_violation_iff`, `art59_family_property_violation_negated_iff`, `art59_family_property_violation_edges` |

**未纳入本模块。** “个人所有财产”“一部或者全部”“必需的生活费用”“扶养的家属”“家属所有或者应有的财产”的认定，第60条以没收财产偿还正当债务的规定，没收财产的执行程序，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第59条第一款前段没收范围为二类择一（or）；后段保留义务违反要件为二要件合取；第二款禁止性规定违反要件为二要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ConfiscationPropertyScopeCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ConfiscationPropertyScopeCrime.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第059条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-confiscation-property-scope.json`](../../../data/semantic_coverage/criminal-confiscation-property-scope.json)。
