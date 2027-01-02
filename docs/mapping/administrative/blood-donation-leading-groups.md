## 《献血法》第七条：鼓励国家工作人员、现役军人和高等学校在校学生率先献血

《中华人民共和国献血法》（cn_04_032，1997-12-29 通过，1998-10-01 施行）第七条：国家鼓励国家工作人员、现役军人和高等学校在校学生率先献血，为树立社会新风尚作表率。

模块 `CnLaw.Semantics.Administrative.BloodDonation.LeadingGroups`，命名空间 `CnLaw.Semantics.Administrative.BloodDonation.LeadingGroups`。与既有 `BloodDonation` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第7条（鼓励率先献血） | 国家鼓励国家工作人员、现役军人和高等学校在校学生率先献血 ∧ 为树立社会新风尚作表率 → 第7条要求成立。 | `art7_leading_groups_iff`, `art7_leading_groups_negated_iff`, `art7_leading_groups_edges` |

**未纳入本模块。** 鼓励举措、三类主体身份及表率作用的认定，均由外部事实或有权解释核定。

**适用说明。** 第7条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.BloodDonation.LeadingGroups`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/LeadingGroups.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_032/articles/第007条.md`；全国覆盖登记见 [`data/semantic_coverage/blood-donation-leading-groups.json`](../../../data/semantic_coverage/blood-donation-leading-groups.json)。
