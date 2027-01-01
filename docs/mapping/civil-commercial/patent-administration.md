## 《专利法》第三条：专利行政管理职责

《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）第三条分两款规定：国务院专利行政部门负责管理全国专利工作、统一受理和审查专利申请并依法授予专利权；省、自治区、直辖市人民政府管理专利工作的部门负责本行政区域内的专利管理工作。

模块 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAdministration`，命名空间 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAdministration`。与既有 `Patent*` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第3条第1款 | 管理全国专利工作 ∧ 统一受理和审查专利申请 ∧ 依法授予专利权 三项全部成立 → 第1款职责要求成立。 | `art3_state_council_department_iff`, `art3_state_council_department_negated_iff`, `art3_state_council_department_edges` |
| 第3条第2款 | 省级专利管理部门负责专利管理工作 ∧ 职责限于本行政区域内 → 第2款要求成立。 | `art3_local_departments_iff`, `art3_local_departments_negated_iff`, `art3_local_departments_edges` |

**未纳入本模块。** 部门职责行使、受理审查与授权行为及本行政区域范围的具体认定，由外部事实或有权解释核定；部门类型不另作主体门控。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAdministration`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentAdministration.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_003/articles/第003条.md`；全国覆盖登记见 [`data/semantic_coverage/patent-administration.json`](../../../data/semantic_coverage/patent-administration.json)。
