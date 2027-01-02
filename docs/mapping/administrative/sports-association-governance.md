## 《体育法》第六十七条：单项体育协会的治理与自律

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第六十七条：单项体育协会应当接受体育行政部门的指导和监管，健全内部治理机制，制定行业规则，加强行业自律。

模块 `CnLaw.Semantics.Administrative.Sports.AssociationGovernance`，命名空间 `CnLaw.Semantics.Administrative.Sports.AssociationGovernance`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第67条（治理与自律） | 接受体育行政部门的指导和监管 ∧ 健全内部治理机制 ∧ 制定行业规则 ∧ 加强行业自律 → 第67条要求成立。 | `art67_association_governance_iff`, `art67_association_governance_negated_iff`, `art67_association_governance_edges` |

**未纳入本模块。** 指导监管、内部治理、行业规则与自律的具体认定，均由外部规范或事实核定。

**适用说明。** 第67条为四要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.AssociationGovernance`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AssociationGovernance.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第067条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-association-governance.json`](../../../data/semantic_coverage/sports-association-governance.json)。
