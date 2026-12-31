## 《体育法》第三十一条：体育教师与体育教练员

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第三十一条：学校应当按照国家有关规定，配足合格的体育教师，保障体育教师享受与其他学科教师同等待遇。学校可以设立体育教练员岗位。学校优先聘用符合相关条件的优秀退役运动员从事学校体育教学、训练活动。

模块 `CnLaw.Semantics.Administrative.Sports.PhysicalEducationTeachersAndCoaches`，命名空间 `CnLaw.Semantics.Administrative.Sports.PhysicalEducationTeachersAndCoaches`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第31条第1款 | 配足合格体育教师 ∧ 保障与其他学科教师同等待遇 → 第31条要求成立。 | `art31_pe_teachers_coaches_iff`, `art31_pe_teachers_coaches_negated_iff`, `art31_pe_teachers_coaches_edges` |
| 第31条第2、3款（supporting） | 学校可以设立体育教练员岗位 ∧ 优先聘用符合条件的优秀退役运动员；条号款号由定理固定。 | `art31_pe_teachers_coaches_iff`, `art31_supporting_provisions` |

**未纳入本模块。** 合格体育教师、同等待遇、教练员岗位与退役运动员聘用的具体认定，均由外部规范或事实核定。

**适用说明。** 第31条为四要件合取；第二款为授权性规范。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.PhysicalEducationTeachersAndCoaches`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.PhysicalEducationTeachersAndCoaches.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第031条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-pe-teachers-coaches.json`](../../../data/semantic_coverage/sports-pe-teachers-coaches.json)。
