## 《非物质文化遗产法》第七条：文化主管部门与有关部门职责

《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）第七条分两款规定国务院文化主管部门与地方文化主管部门的保护保存职责，以及县级以上人民政府其他有关部门在职责范围内的职责。

模块 `CnLaw.Semantics.Administrative.IntangibleHeritage.ResponsibleDepartments`，命名空间 `CnLaw.Semantics.Administrative.IntangibleHeritage.ResponsibleDepartments`。与既有 `IntangibleHeritage` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第7条第1款（文化主管部门职责） | 国务院文化主管部门负责全国保护保存工作 ∧ 县级以上地方文化主管部门负责本行政区域内保护保存工作 → 第1款要求成立。 | `art7_culture_department_responsibilities_iff`, `art7_culture_department_responsibilities_negated_iff`, `art7_culture_department_responsibilities_edges` |
| 第7条第2款（其他有关部门职责） | 县级以上人民政府其他有关部门 ∧ 在各自职责范围内负责有关保护保存工作 → 第2款要求成立。 | `art7_other_department_responsibilities_iff`, `art7_other_department_responsibilities_negated_iff`, `art7_other_department_responsibilities_edges` |

**未纳入本模块。** 主管部门范围、职责范围及具体负责事项的认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.ResponsibleDepartments`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/ResponsibleDepartments.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_056/articles/第007条.md`；全国覆盖登记见 [`data/semantic_coverage/intangible-heritage-responsible-departments.json`](../../../data/semantic_coverage/intangible-heritage-responsible-departments.json)。
