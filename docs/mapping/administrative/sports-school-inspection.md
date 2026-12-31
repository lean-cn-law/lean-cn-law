## 《体育法》第三十五条：学校体育督导

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第三十五条：各级教育督导机构应当对学校体育实施督导，并向社会公布督导报告。

模块 `CnLaw.Semantics.Administrative.Sports.SchoolSportsInspection`，命名空间 `CnLaw.Semantics.Administrative.Sports.SchoolSportsInspection`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第35条（学校体育督导） | 各级教育督导机构对学校体育实施督导 ∧ 向社会公布督导报告 → 第35条要求成立。 | `art35_school_sports_inspection_iff`, `art35_school_sports_inspection_negated_iff`, `art35_school_sports_inspection_edges` |

**未纳入本模块。** 实施督导与公布报告的具体认定，均由外部规范或事实核定。

**适用说明。** 第35条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.SchoolSportsInspection`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SchoolSportsInspection.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第035条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-school-inspection.json`](../../../data/semantic_coverage/sports-school-inspection.json)。
