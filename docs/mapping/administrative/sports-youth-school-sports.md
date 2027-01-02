## 《体育法》第十条：青少年和学校体育

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第十条：国家优先发展青少年和学校体育，坚持体育和教育融合，文化学习和体育锻炼协调，体魄与人格并重，促进青少年全面发展。

模块 `CnLaw.Semantics.Administrative.Sports.YouthAndSchoolSports`，命名空间 `CnLaw.Semantics.Administrative.Sports.YouthAndSchoolSports`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第10条（青少年和学校体育） | 优先发展青少年和学校体育 ∧ 坚持体育和教育融合 ∧ 文化学习和体育锻炼协调 ∧ 体魄与人格并重 ∧ 促进青少年全面发展 → 第10条要求成立。 | `art10_youth_school_sports_iff`, `art10_youth_school_sports_negated_iff`, `art10_youth_school_sports_edges` |

**未纳入本模块。** 各项要求与青少年全面发展的具体认定，均由外部规范或事实核定。

**适用说明。** 第10条为五要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.YouthAndSchoolSports`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.YouthAndSchoolSports.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第010条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-youth-school-sports.json`](../../../data/semantic_coverage/sports-youth-school-sports.json)。
