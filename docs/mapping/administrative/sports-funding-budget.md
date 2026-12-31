## 《体育法》第七十七条：体育事业经费预算与投入机制

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第七十七条：县级以上人民政府应当将体育事业经费列入本级预算，建立与国民经济和社会发展相适应的投入机制。

模块 `CnLaw.Semantics.Administrative.Sports.SportsFundingBudget`，命名空间 `CnLaw.Semantics.Administrative.Sports.SportsFundingBudget`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第77条（经费预算） | 县级以上人民政府将体育事业经费列入本级预算 ∧ 建立与国民经济和社会发展相适应的投入机制 → 第77条要求成立。 | `art77_sports_funding_budget_iff`, `art77_sports_funding_budget_negated_iff`, `art77_sports_funding_budget_edges` |

**未纳入本模块。** 预算列入与投入机制的具体认定，均由外部规范或事实核定。

**适用说明。** 第77条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.SportsFundingBudget`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsFundingBudget.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第077条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-funding-budget.json`](../../../data/semantic_coverage/sports-funding-budget.json)。
