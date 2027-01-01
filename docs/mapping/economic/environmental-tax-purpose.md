## 《环境保护税法》第一条：立法目的

《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）第一条：为了保护和改善环境，减少污染物排放，推进生态文明建设，制定本法。

模块 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPurpose`，命名空间 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPurpose`。与既有 `EnvironmentalTaxDischarge`、`EnvironmentalTaxDischargeEvidence`、`EnvironmentalTaxReduction`、`EnvironmentalTaxFiling` 不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第1条 | 保护和改善环境 ∧ 减少污染物排放 ∧ 推进生态文明建设 三项均成立 → 第1条立法目的要求成立。 | `art1_iff`, `art1_negated_iff`, `art1_edges` |

**未纳入本模块。** 三项立法目的实现情况的认定，均由外部事实或有权解释核定；本条规定立法目的，不直接设定具体权利义务。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPurpose`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxPurpose.lean --check-downstream`（生成 9 个候选：9 有效、0 无效；拦截 9/9，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_049/articles/第001条.md`；全国覆盖登记见 [`data/semantic_coverage/environmental-tax-purpose.json`](../../../data/semantic_coverage/environmental-tax-purpose.json)。
