## 《献血法》第四条：卫生行政部门监督管理与红十字会参与推动

《中华人民共和国献血法》（cn_04_032，1997-12-29 通过，1998-10-01 施行）第四条分两款：县级以上各级人民政府卫生行政部门监督管理献血工作；各级红十字会依法参与、推动献血工作。

模块 `CnLaw.Semantics.Administrative.BloodDonation.SupervisionAndRedCross`，命名空间 `CnLaw.Semantics.Administrative.BloodDonation.SupervisionAndRedCross`。与既有 `BloodDonation` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第4条第1款（卫生行政部门监督） | 县级以上各级人民政府卫生行政部门 ∧ 监督管理献血工作 → 第1款要求成立。 | `art4_health_department_supervision_iff`, `art4_health_department_supervision_negated_iff`, `art4_health_department_supervision_edges` |
| 第4条第2款（红十字会参与推动） | 各级红十字会 ∧ 依法参与、推动献血工作 → 第2款要求成立。 | `art4_red_cross_participation_iff`, `art4_red_cross_participation_negated_iff`, `art4_red_cross_participation_edges` |

**未纳入本模块。** 行政部门层级、红十字会主体资格、监督管理和参与推动行为的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.BloodDonation.SupervisionAndRedCross`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/SupervisionAndRedCross.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_032/articles/第004条.md`；全国覆盖登记见 [`data/semantic_coverage/blood-donation-supervision-red-cross.json`](../../../data/semantic_coverage/blood-donation-supervision-red-cross.json)。
