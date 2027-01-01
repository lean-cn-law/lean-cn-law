## 《环境保护税法》第二十二条：海洋工程排污的申报缴纳办法

《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）第二十二条：纳税人从事海洋工程向中华人民共和国管辖海域排放应税大气污染物、水污染物或者固体废物，申报缴纳环境保护税的具体办法，由国务院税务主管部门会同国务院生态环境主管部门规定。

模块 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxMarineEngineering`，命名空间 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxMarineEngineering`。与既有 `EnvironmentalTaxDischarge` 等模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第22条 | 从事海洋工程向我国管辖海域排放应税污染物情形成立时，具体办法须由国务院税务主管部门 ∧ 会同国务院生态环境主管部门规定；情形不成立视为未触发。 | `art22_iff`, `art22_negated_iff`, `art22_edges` |

**未纳入本模块。** 海洋工程、中华人民共和国管辖海域、应税污染物范围及具体办法的认定，由外部事实或有权解释核定；制定主体为国务院税务主管部门会同国务院生态环境主管部门，不另作主体类型门控。

**适用说明。** 采用强克莱尼条件规范模型 `condition.not.or consequence`；模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxMarineEngineering`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxMarineEngineering.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_049/articles/第022条.md`；全国覆盖登记见 [`data/semantic_coverage/environmental-tax-marine-engineering.json`](../../../data/semantic_coverage/environmental-tax-marine-engineering.json)。
