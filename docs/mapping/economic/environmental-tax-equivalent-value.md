## 《环境保护税法》第八条：污染当量数计算与当量值附表

《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）第八条：应税大气污染物、水污染物的污染当量数，以排放量除以污染当量值计算；每种污染物的具体污染当量值依照所附《应税污染物和当量值表》执行。

模块 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxEquivalentValue`，命名空间 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxEquivalentValue`。与既有 `EnvironmentalTaxDischarge` 等模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第8条 | 大气污染物按排放量除以当量值计算 ∧ 水污染物按排放量除以当量值计算 ∧ 具体当量值依照所附《应税污染物和当量值表》执行 三项全部成立 → 第8条要求成立。 | `art8_iff`, `art8_negated_iff`, `art8_edges` |

**未纳入本模块。** 排放量、污染当量值、具体计算结果及附表条目的认定，均由外部事实或有权解释核定；本模块不进行数值运算转录。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxEquivalentValue`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxEquivalentValue.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_049/articles/第008条.md`；全国覆盖登记见 [`data/semantic_coverage/environmental-tax-equivalent-value.json`](../../../data/semantic_coverage/environmental-tax-equivalent-value.json)。
