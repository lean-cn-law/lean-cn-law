## 《体育法》第二十八条：学生（青年）运动会与学校体育运动会

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第二十八条：国家定期举办全国学生（青年）运动会。地方各级人民政府应当结合实际，定期组织本地区学生（青年）运动会。学校应当每学年至少举办一次全校性的体育运动会。鼓励公共体育场地设施免费向学校开放使用，为学校举办体育运动会提供服务保障。鼓励学校开展多种形式的学生体育交流活动。

模块 `CnLaw.Semantics.Administrative.Sports.StudentYouthGames`，命名空间 `CnLaw.Semantics.Administrative.Sports.StudentYouthGames`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第28条第1款 | 国家定期举办全国学生（青年）运动会 ∧ 地方各级政府结合实际定期组织本地区学生（青年）运动会 → 第28条要求成立。 | `art28_student_youth_games_iff`, `art28_student_youth_games_negated_iff`, `art28_student_youth_games_edges` |
| 第28条第2款（supporting） | 学校每学年至少举办一次全校性体育运动会；条号款号由定理固定。 | `art28_student_youth_games_iff`, `art28_supporting_provisions` |
| 第28条第3、4款（supporting） | 鼓励公共体育场地设施免费向学校开放并提供服务保障 ∧ 鼓励学校开展多种形式学生体育交流活动；条号款号由定理固定。 | `art28_student_youth_games_iff`, `art28_supporting_provisions` |

**未纳入本模块。** “定期”“每学年至少一次”“结合实际”等具体认定，均由外部规范或事实核定；第三、四款为鼓励性规范。

**适用说明。** 第28条为五要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.StudentYouthGames`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.StudentYouthGames.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第028条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-student-youth-games.json`](../../../data/semantic_coverage/sports-student-youth-games.json)。
