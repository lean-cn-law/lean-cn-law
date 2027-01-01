## 《环境保护税法》第二十八条：征收环境保护税与停止征收排污费

《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）第二十八条：自本法施行之日起，依照本法规定征收环境保护税，不再征收排污费。

模块 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxTransition`，命名空间 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxTransition`。与既有 `EnvironmentalTaxDischarge` 等模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第28条 | 自本法施行之日起依照本法规定征收环境保护税 ∧ 不再征收排污费 两项均成立 → 第28条要求成立。 | `art28_iff`, `art28_negated_iff`, `art28_edges` |

**未纳入本模块。** 本法施行日期、环境保护税征收及排污费停征事实，由外部事实或有权解释核定；具体施行日期见第29条。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxTransition`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxTransition.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_049/articles/第028条.md`；全国覆盖登记见 [`data/semantic_coverage/environmental-tax-transition.json`](../../../data/semantic_coverage/environmental-tax-transition.json)。
