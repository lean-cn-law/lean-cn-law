## 《体育法》第一百一十一条：学校违法责任

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第一百一十一条：学校违反本法有关规定的，由有关主管部门责令改正；对负有责任的领导人员和直接责任人员依法给予处分。

模块 `CnLaw.Semantics.Administrative.Sports.SchoolLiability`，命名空间 `CnLaw.Semantics.Administrative.Sports.SchoolLiability`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第111条（学校责任） | 学校违反本法有关规定 ∧ 有关主管部门责令改正 ∧ 对责任人员依法给予处分 → 第111条要求成立。 | `art111_school_liability_iff`, `art111_school_liability_negated_iff`, `art111_school_liability_edges` |

**未纳入本模块。** 学校违规、责令改正与责任人员处分的具体认定，均由外部规范或事实核定。

**适用说明。** 第111条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.SchoolLiability`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SchoolLiability.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第111条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-school-liability.json`](../../../data/semantic_coverage/sports-school-liability.json)。
