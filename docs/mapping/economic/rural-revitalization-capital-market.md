## 《乡村振兴促进法》第六十四条：多层次资本市场与农产品期货

《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）第六十四条：国家健全多层次资本市场，多渠道推动涉农企业股权融资，发展并规范债券市场，促进涉农企业利用多种方式融资；丰富农产品期货品种，发挥期货市场价格发现和风险分散功能。

模块 `CnLaw.Semantics.Economic.RuralRevitalization.CapitalMarket`，命名空间 `CnLaw.Semantics.Economic.RuralRevitalization.CapitalMarket`。与既有 `RuralRevitalization` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第64条 | 健全多层次资本市场 ∧ 多渠道推动股权融资 ∧ 发展并规范债券市场 ∧ 促进多种方式融资 ∧ 丰富农产品期货品种 ∧ 发挥期货市场价格发现和风险分散功能 全部成立 → 第64条要求成立。 | `art64_iff`, `art64_negated_iff`, `art64_edges` |

**未纳入本模块。** 各项任务是否履行及“多层次资本市场”“多种方式”“价格发现和风险分散功能”的认定，均由外部事实或有权解释核定。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.RuralRevitalization.CapitalMarket`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/CapitalMarket.lean --check-downstream`（生成 22 个候选：22 有效、0 无效；拦截 22/22，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_060/articles/第064条.md`；全国覆盖登记见 [`data/semantic_coverage/rural-revitalization-capital-market.json`](../../../data/semantic_coverage/rural-revitalization-capital-market.json)。
