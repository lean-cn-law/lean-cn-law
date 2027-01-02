## 《环境保护税法》第三条：应税污染物定义

《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）第三条：本法所称应税污染物，是指本法所附《环境保护税税目税额表》、《应税污染物和当量值表》规定的大气污染物、水污染物、固体废物和噪声。

模块 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutants`，命名空间 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutants`。与既有 `EnvironmentalTaxDischarge` 等模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第3条 | 大气污染物 ∧ 水污染物 ∧ 固体废物 ∧ 噪声 四类均属于所附两表规定的应税污染物的，第3条定义要求成立。 | `art3_iff`, `art3_negated_iff`, `art3_edges` |

**未纳入本模块。** 具体污染物是否落入《环境保护税税目税额表》《应税污染物和当量值表》规定的税目与当量值范围，由外部事实或有权解释核定；本条为四类列举，不另行扩张应税污染物类别。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutants`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxPollutants.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_049/articles/第003条.md`；全国覆盖登记见 [`data/semantic_coverage/environmental-tax-pollutants.json`](../../../data/semantic_coverage/environmental-tax-pollutants.json)。
