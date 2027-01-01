## 《黑土地保护法》第十条：黑土地保护规划

《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）第十条分三款规定黑土地保护工作纳入国民经济和社会发展规划、国土空间规划充分考虑黑土地保护，以及农业农村主管部门会同有关部门编制黑土地保护规划并衔接、落地和公布。

模块 `CnLaw.Semantics.Ecology.BlackSoil.PlanningSystem`，命名空间 `CnLaw.Semantics.BlackSoil.PlanningSystem`。与既有 `BlackSoil` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第10条第1款 | 纳入国民经济和社会发展规划 ∧ 县级以上政府落实纳入 → 第1款要求成立。 | `art10_paragraph1_iff`, `art10_paragraph1_negated_iff`, `art10_paragraph1_edges` |
| 第10条第2款 | 充分考虑保护黑土地及周边生态环境 ∧ 合理布局各类用途土地 ∧ 利于水蚀风蚀预防治理 → 第2款要求成立。 | `art10_paragraph2_iff`, `art10_paragraph2_negated_iff`, `art10_paragraph2_edges` |
| 第10条第3款 | 编制依据、集中连片治理、规划内容、遏制退化、提升质量、改善生态、规划衔接、落实到地块、社会公布 九项全部成立 → 第3款要求成立。 | `art10_paragraph3_iff`, `art10_paragraph3_negated_iff`, `art10_paragraph3_edges` |

**未纳入本模块。** 规划纳入、布局、编制、衔接及公布的具体认定，由外部事实或有权解释核定；“等”为不穷尽列举。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Ecology.BlackSoil.PlanningSystem`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/PlanningSystem.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_07_021/articles/第010条.md`；全国覆盖登记见 [`data/semantic_coverage/black-soil-planning-system.json`](../../../data/semantic_coverage/black-soil-planning-system.json)。
