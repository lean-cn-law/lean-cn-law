## 《非物质文化遗产法》第六条：规划纳入、财政预算与区域扶持

《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）第六条分款规定县级以上人民政府将非遗保护、保存工作纳入本级国民经济和社会发展规划并列入财政预算，以及国家扶持民族地区、边远地区、贫困地区的保护保存工作。

模块 `CnLaw.Semantics.Administrative.IntangibleHeritage.PlanningAndFiscalSupport`，命名空间 `CnLaw.Semantics.Administrative.IntangibleHeritage.PlanningAndFiscalSupport`。与既有 `IntangibleHeritage` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第6条第1款（规划与预算） | 县级以上人民政府 ∧ 纳入本级国民经济和社会发展规划 ∧ 保护、保存经费列入本级财政预算 → 第1款要求成立。 | `art6_planning_and_budget_iff`, `art6_planning_and_budget_negated_iff`, `art6_planning_and_budget_edges` |
| 第6条第2款（区域扶持） | 民族地区、边远地区、贫困地区 ∧ 国家扶持其保护、保存工作 → 第2款要求成立。 | `art6_regional_support_iff`, `art6_regional_support_negated_iff`, `art6_regional_support_edges` |

**未纳入本模块。** 政府层级、规划纳入、预算列入、地区类别及国家扶持的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.PlanningAndFiscalSupport`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/PlanningAndFiscalSupport.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_056/articles/第006条.md`；全国覆盖登记见 [`data/semantic_coverage/intangible-heritage-planning-support.json`](../../../data/semantic_coverage/intangible-heritage-planning-support.json)。
