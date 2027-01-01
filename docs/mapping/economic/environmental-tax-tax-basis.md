## 《环境保护税法》第七条：计税依据

《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）第七条：应税污染物的计税依据按照四类方法确定——大气污染物和水污染物按排放量折合的污染当量数确定，固体废物按固体废物排放量确定，噪声按超过国家规定标准的分贝数确定。

模块 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxTaxBasis`，命名空间 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxTaxBasis`。与既有 `EnvironmentalTaxDischarge` 等模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第7条 | 大气污染物按污染当量数 ∧ 水污染物按污染当量数 ∧ 固体废物按排放量 ∧ 噪声按超标分贝数 四类全部成立 → 第7条要求成立。 | `art7_iff`, `art7_negated_iff`, `art7_edges` |

**未纳入本模块。** 污染物排放量、污染当量数、固体废物排放量及超标分贝数的具体认定和计算，由外部事实或有权解释核定。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxTaxBasis`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxTaxBasis.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_049/articles/第007条.md`；全国覆盖登记见 [`data/semantic_coverage/environmental-tax-tax-basis.json`](../../../data/semantic_coverage/environmental-tax-tax-basis.json)。
