## 《体育法》第二十五条：学校体育评价与体育行政部门支持

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第二十五条：教育行政部门和学校应当将体育纳入学生综合素质评价范围，将达到国家学生体质健康标准要求作为教育教学考核的重要内容，培养学生体育锻炼习惯，提升学生体育素养。体育行政部门应当在传授体育知识技能、组织体育训练、举办体育赛事活动、管理体育场地设施等方面为学校提供指导和帮助，并配合教育行政部门推进学校运动队和高水平运动队建设。

模块 `CnLaw.Semantics.Administrative.Sports.SchoolSportsEvaluationAndSupport`，命名空间 `CnLaw.Semantics.Administrative.Sports.SchoolSportsEvaluationAndSupport`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第25条第1款 | 将体育纳入综合素质评价 ∧ 将达到体质健康标准要求作为考核重要内容 ∧ 培养锻炼习惯 ∧ 提升体育素养 → 第25条要求成立。 | `art25_school_sports_evaluation_support_iff`, `art25_school_sports_evaluation_support_negated_iff`, `art25_school_sports_evaluation_support_edges` |
| 第25条第2款（supporting） | 体育行政部门为学校提供指导和帮助 ∧ 配合教育行政部门推进学校运动队和高水平运动队建设；条号款号由定理固定。 | `art25_school_sports_evaluation_support_iff`, `art25_supporting_provision` |

**未纳入本模块。** 综合素质评价、体质健康标准、指导帮助与运动队建设的具体认定，均由外部规范或事实核定；“等”为开放式列举。

**适用说明。** 第25条为六要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.SchoolSportsEvaluationAndSupport`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SchoolSportsEvaluationAndSupport.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第025条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-school-evaluation-support.json`](../../../data/semantic_coverage/sports-school-evaluation-support.json)。
