## 《环境保护税法》第十一条：应纳税额计算方法

《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）第十一条规定环境保护税应纳税额的四类计算方法：大气和水污染物为污染当量数乘以具体适用税额，固体废物为排放量乘以具体适用税额，噪声为超过国家规定标准的分贝数对应的具体适用税额。

模块 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPayable`，命名空间 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPayable`。与既有 `EnvironmentalTaxDischarge` 等模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第11条 | 大气污染当量数×税额 ∧ 水污染当量数×税额 ∧ 固体废物排放量×税额 ∧ 噪声超标分贝数对应税额 四类计算规则均成立 → 第11条要求成立。 | `art11_iff`, `art11_negated_iff`, `art11_edges` |

**未纳入本模块。** 污染当量数、固体废物排放量、超标分贝数及具体适用税额的数值认定，由外部事实或有权解释核定；具体数值计算依相应数据另核。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPayable`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxPayable.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_049/articles/第011条.md`；全国覆盖登记见 [`data/semantic_coverage/environmental-tax-payable.json`](../../../data/semantic_coverage/environmental-tax-payable.json)。
