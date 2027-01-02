## 《母婴保健法》第一至六条：总则（章批次）

[《中华人民共和国母婴保健法》](https://wjw.beijing.gov.cn/zwgk_20040/zcwj2022/flfg/202304/t20230407_2992827.html)（`cn_06_011`）于 2017-11-04 第二次修正，2017-11-05 施行。本批按第一章总则合批覆盖第 1 至 6 条（第2、3、4条各两款），共 9 个模型。

模块 `CnLaw.Semantics.Social.MaternalInfantHealth.GeneralProvisions`，命名空间同。与既有 `MaternalInfantHealth.CareServices`、`MedicalAdvice`、`Appraisal`、`RegionalResponsibilities`、`Practice` 及在途第21、24条 PR 不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第1条 | 保障母亲和婴儿健康 ∧ 提高出生人口素质 ∧ 根据宪法 → 立法目的成立。 | `art1_iff`, `art1_negated_iff`, `art1_edges` |
| 第2条第1款 | 发展母婴保健事业 ∧ 提供必要条件和物质帮助 ∧ 使母亲和婴儿获得医疗保健服务 → 要求成立。 | `art2_paragraph1_iff`, `art2_paragraph1_negated_iff`, `art2_paragraph1_edges` |
| 第2条第2款 | 边远贫困地区 → 国家给予扶持；不属于视为未触发。 | `art2_paragraph2_iff`, `art2_paragraph2_negated_iff`, `art2_paragraph2_edges` |
| 第3条第1款 | 各级人民政府 → 领导母婴保健工作。 | `art3_paragraph1_iff`, `art3_paragraph1_negated_iff`, `art3_paragraph1_edges` |
| 第3条第2款 | 母婴保健事业 → 纳入国民经济和社会发展计划。 | `art3_paragraph2_iff`, `art3_paragraph2_negated_iff`, `art3_paragraph2_edges` |
| 第4条第1款 | 国务院卫生行政部门 → 主管全国工作 ∧ 提出分级分类指导原则 ∧ 实施监督管理。 | `art4_paragraph1_iff`, `art4_paragraph1_negated_iff`, `art4_paragraph1_edges` |
| 第4条第2款 | 国务院其他有关部门 ∧ 各自职责范围 → 配合卫生行政部门做好工作。 | `art4_paragraph2_iff`, `art4_paragraph2_negated_iff`, `art4_paragraph2_edges` |
| 第5条 | 鼓励支持教育科研 ∧ 推广先进实用技术 ∧ 普及科学知识 → 要求成立。 | `art5_iff`, `art5_negated_iff`, `art5_edges` |
| 第6条 | 母婴保健工作显著成绩 ∨ 科学研究显著成果 → 给予奖励；两项均不成立视为未触发。 | `art6_iff`, `art6_negated_iff`, `art6_edges` |

**未纳入本批。** 第7至39条中未覆盖的第12、13、15、34–36、38、39条留待后续批次；第21、24条已有在途专题 PR，不重复；其余已由既有模块覆盖。第2条第2款“边远贫困地区”、第4条“分级分类指导原则”、第6条“显著成绩/显著成果”由外部事实或有权解释核定；本批不作为立法缺陷定性。

**适用说明。** 本批 9 个模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。

**验证。** `lake build CnLaw.Semantics.Social.MaternalInfantHealth.GeneralProvisions`；`python scripts/check_semantics_conformance.py --base origin/main`；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/MaternalInfantHealth/GeneralProvisions.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）；`python scripts/check_anti_false_negative.py --files CnLaw/Semantics/Social/MaternalInfantHealth/GeneralProvisions.lean`（0 blocking）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_06_011/articles/第001至006条.md`；全国覆盖登记见 [`data/semantic_coverage/maternal-health-general-provisions.json`](../../../data/semantic_coverage/maternal-health-general-provisions.json)。
