## 《社区矫正法》第五十五条：未成年对象的义务教育与年满十六周岁对象的就业帮扶

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：对未完成义务教育的未成年社区矫正对象，社区矫正机构应当通知并配合教育部门为其完成义务教育提供条件。未成年社区矫正对象的监护人应当依法保证其按时入学接受并完成义务教育。年满十六周岁的社区矫正对象有就业意愿的，社区矫正机构可以协调有关部门和单位为其提供职业技能培训，给予就业指导和帮助。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.MinorEducationEmployment`，命名空间 `CnLaw.Semantics.CommunityCorrections.MinorEducationEmployment`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第55条第一款第一句（机构义务教育配合） | 未完成义务教育的未成年社区矫正对象 ∧ 通知并配合教育部门 ∧ 为其完成义务教育提供条件 → 第55条第一款第一句要求成立。 | `art55_compulsory_education_institution_iff`, `art55_compulsory_education_institution_negated_iff`, `art55_compulsory_education_institution_edges` |
| 第55条第一款第二句（监护人保证入学） | 未成年社区矫正对象的监护人 ∧ 依法保证其按时入学接受并完成义务教育 → 第55条第一款第二句要求成立。 | `art55_guardian_compulsory_education_iff`, `art55_guardian_compulsory_education_negated_iff`, `art55_guardian_compulsory_education_edges` |
| 第55条第二款（年满十六周岁就业帮扶） | 年满十六周岁的社区矫正对象 ∧ 有就业意愿 ∧ 协调有关部门和单位提供职业技能培训、给予就业指导和帮助 → 第55条第二款要求成立。 | `art55_employment_support_sixteen_plus_iff`, `art55_employment_support_sixteen_plus_negated_iff`, `art55_employment_support_sixteen_plus_edges` |
| 第55条第二款（年龄阈值，Nat 模型） | 年龄满 16 周岁成立；不满 16 周岁否定（边界 15/16）。 | `art55_sixteen_age_threshold_iff`, `art55_sixteen_age_threshold_negated_iff`, `art55_sixteen_age_threshold_edges` |

**未纳入本模块。** “未完成义务教育”“教育部门”“依法保证”“按时入学”“就业意愿”“有关部门和单位”的认定，均由外部规范或事实核定；“年满十六周岁”由 Nat 年龄阈值模型核验（边界 15/16）。

**适用说明。** 第55条第一、二款为合取结构；另有 Nat 年龄阈值模型对应“年满十六周岁”。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.MinorEducationEmployment`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.MinorEducationEmployment.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第055条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-minor-education-employment.json`](../../../data/semantic_coverage/community-corrections-minor-education-employment.json)。
