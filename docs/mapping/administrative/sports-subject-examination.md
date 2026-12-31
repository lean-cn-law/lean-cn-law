## 《体育法》第二十九条：体育科目学业水平考试

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第二十九条：国家将体育科目纳入初中、高中学业水平考试范围，建立符合学科特点的考核机制。病残等特殊体质学生的体育科目考核，应当充分考虑其身体状况。

模块 `CnLaw.Semantics.Administrative.Sports.SportsSubjectExamination`，命名空间 `CnLaw.Semantics.Administrative.Sports.SportsSubjectExamination`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第29条第1款 | 将体育科目纳入初中、高中学业水平考试范围 ∧ 建立符合学科特点的考核机制 → 第29条要求成立。 | `art29_sports_subject_examination_iff`, `art29_sports_subject_examination_negated_iff`, `art29_sports_subject_examination_edges` |
| 第29条第2款（supporting） | 对病残等特殊体质学生的体育科目考核充分考虑其身体状况；条号款号由定理固定。 | `art29_sports_subject_examination_iff`, `art29_supporting_provision` |

**未纳入本模块。** 学业水平考试范围、考核机制与特殊体质学生身体状况考虑的具体认定，均由外部规范或事实核定。

**适用说明。** 第29条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.SportsSubjectExamination`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsSubjectExamination.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第029条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-subject-examination.json`](../../../data/semantic_coverage/sports-subject-examination.json)。
