## 《环境保护税法》第十条：排放量与分贝数的计算方法和顺序

《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）第十条规定应税大气污染物、水污染物、固体废物排放量和噪声分贝数按四类方法和顺序计算：自动监测数据、监测机构监测数据、排污系数与物料衡算方法、省级抽样测算核定。

模块 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxCalculationMethods`，命名空间 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxCalculationMethods`。与既有 `EnvironmentalTaxDischarge` 等模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第10条 | 安装使用自动监测设备的按自动监测数据 ∧ 未安装的按监测机构数据 ∧ 不具备监测条件的按排污系数物料衡算 ∧ 不能按前三项的按省级抽样测算核定计算，四项条件规范均成立 → 第10条要求成立。 | `art10_iff`, `art10_negated_iff`, `art10_edges` |

**未纳入本模块。** 各项适用条件、监测数据、排污系数、物料衡算与抽样测算结果的认定，由外部事实或有权解释核定；四项按条文顺序排列，不另设互斥不等式。

**适用说明。** 采用强克莱尼条件规范模型 `condition.not.or consequence`；模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxCalculationMethods`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxCalculationMethods.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_049/articles/第010条.md`；全国覆盖登记见 [`data/semantic_coverage/environmental-tax-calculation-methods.json`](../../../data/semantic_coverage/environmental-tax-calculation-methods.json)。
