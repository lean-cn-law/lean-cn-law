## 《环境保护税法》第二十一条：核定计算情形下的税务机关核定

《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）第二十一条：依照本法第十条第四项的规定核定计算污染物排放量的，由税务机关会同生态环境主管部门核定污染物排放种类、数量和应纳税额。

模块 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxVerification`，命名空间 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxVerification`。与既有 `EnvironmentalTaxDischarge` 等模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第21条 | 依照第10条第4项核定计算污染物排放量成立时，税务机关会同生态环境主管部门核定种类 ∧ 数量 ∧ 应纳税额三项均须成立；条件不成立视为未触发。 | `art21_iff`, `art21_negated_iff`, `art21_edges` |

**未纳入本模块。** 第10条第4项适用情形、核定结论及核定行为，由外部事实或有权解释核定；核定主体为税务机关会同生态环境主管部门，不另作主体类型门控。

**适用说明。** 采用强克莱尼条件规范模型 `condition.not.or consequence`；模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxVerification`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxVerification.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_049/articles/第021条.md`；全国覆盖登记见 [`data/semantic_coverage/environmental-tax-verification.json`](../../../data/semantic_coverage/environmental-tax-verification.json)。
