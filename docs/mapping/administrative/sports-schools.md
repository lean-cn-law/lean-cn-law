## 《体育法》第三十八条：体育运动学校

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第三十八条：各级各类体育运动学校应当对适龄学生依法实施义务教育，并根据国务院体育行政部门制定的教学训练大纲开展业余体育训练。教育行政部门应当将体育运动学校的文化教育纳入管理范围。各级人民政府应当在场地、设施、资金、人员等方面对体育运动学校予以支持。

模块 `CnLaw.Semantics.Administrative.Sports.SportsSchools`，命名空间 `CnLaw.Semantics.Administrative.Sports.SportsSchools`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第38条第1款 | 体育运动学校对适龄学生依法实施义务教育 ∧ 根据大纲开展业余体育训练 → 第38条要求成立。 | `art38_sports_schools_iff`, `art38_sports_schools_negated_iff`, `art38_sports_schools_edges` |
| 第38条第2、3款（supporting） | 教育行政部门将文化教育纳入管理范围 ∧ 各级人民政府在场地、设施、资金、人员等方面支持；条号款号由定理固定。 | `art38_sports_schools_iff`, `art38_supporting_provisions` |

**未纳入本模块。** 义务教育实施、教学训练大纲、文化教育管理范围与政府支持的具体认定，均由外部规范或事实核定；“等”为开放式列举。

**适用说明。** 第38条为四要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.SportsSchools`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsSchools.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第038条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-schools.json`](../../../data/semantic_coverage/sports-schools.json)。
