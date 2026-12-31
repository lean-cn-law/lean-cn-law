## 《体育法》第四十二条：运动员培养、教育与义务

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第四十二条：国家加强对运动员的培养和管理，对运动员进行爱国主义、集体主义和社会主义教育，以及道德、纪律和法治教育。运动员应当积极参加训练和竞赛，团结协作，勇于奉献，顽强拼搏，不断提高竞技水平。

模块 `CnLaw.Semantics.Administrative.Sports.AthleteTrainingAndEducation`，命名空间 `CnLaw.Semantics.Administrative.Sports.AthleteTrainingAndEducation`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第42条第1款 | 加强培养和管理 ∧ 开展爱国主义、集体主义、社会主义及道德、纪律、法治教育 → 第42条要求成立。 | `art42_athlete_training_education_iff`, `art42_athlete_training_education_negated_iff`, `art42_athlete_training_education_edges` |
| 第42条第2款（supporting） | 积极参加训练竞赛 ∧ 团结协作 ∧ 勇于奉献 ∧ 顽强拼搏 ∧ 不断提高竞技水平；条号款号由定理固定。 | `art42_athlete_training_education_iff`, `art42_supporting_provision` |

**未纳入本模块。** 教育培训内容与运动员义务各项的具体认定，均由外部规范或事实核定。

**适用说明。** 第42条为七要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.AthleteTrainingAndEducation`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AthleteTrainingAndEducation.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第042条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-athlete-training-education.json`](../../../data/semantic_coverage/sports-athlete-training-education.json)。
