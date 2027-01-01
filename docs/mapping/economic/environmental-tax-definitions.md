## 《环境保护税法》第二十五条：法定用语含义

《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）第二十五条界定污染当量、排污系数和物料衡算三项用语，并规定同一介质相同污染当量的不同污染物污染程度基本相当。

模块 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDefinitions`，命名空间 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDefinitions`。与既有 `EnvironmentalTaxDischarge` 等模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第25条 | 污染当量定义 ∧ 同一介质相同当量污染程度基本相当 ∧ 排污系数定义 ∧ 物料衡算定义 四项全部成立 → 第25条定义要求成立。 | `art25_iff`, `art25_negated_iff`, `art25_edges` |

**未纳入本模块。** “环境有害程度”“技术经济性”“正常技术经济和管理条件”“物质质量守恒”等判断在具体个案中的适用，由外部事实或有权解释核定。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDefinitions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxDefinitions.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_049/articles/第025条.md`；全国覆盖登记见 [`data/semantic_coverage/environmental-tax-definitions.json`](../../../data/semantic_coverage/environmental-tax-definitions.json)。
