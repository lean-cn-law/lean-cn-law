## 《刑法》第二条：刑法的任务（宣示性条款）

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二条：中华人民共和国刑法的任务，是用刑罚同一切犯罪行为作斗争，以保卫国家安全，保卫人民民主专政的政权和社会主义制度，保护国有财产和劳动群众集体所有的财产，保护公民私人所有的财产，保护公民的人身权利、民主权利和其他权利，维护社会秩序、经济秩序，保障社会主义建设事业的顺利进行。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.CriminalLawTasksCrime` · 命名空间 `CnLaw.Semantics.CriminalLawTasks`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第2条（刑法任务，宣示性） | 用刑罚同一切犯罪行为作斗争 ∧ 保卫国家安全 ∧ 保卫人民民主专政的政权和社会主义制度 ∧ 保护国有财产和劳动群众集体所有的财产 ∧ 保护公民私人所有的财产 ∧ 保护公民的人身权利、民主权利和其他权利 ∧ 维护社会秩序、经济秩序 ∧ 保障社会主义建设事业的顺利进行 → 第2条刑法任务的范畴要件成立。 | `art2_criminal_law_tasks_iff`, `art2_criminal_law_tasks_negated_iff`, `art2_criminal_law_tasks_edges` |

**未纳入本模块。** 本模块为宣示性条款的条目化核验，不产生定罪处刑后果；各项任务目标的解释性认定，第1条立法目的、第3条至第5条基本原则与具体条文，均由外部规范或事实核定。

**适用说明。** 第2条为宣示性刑法任务条款，本模型仅核其八项任务的合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CriminalLawTasksCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.CriminalLawTasksCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第002条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-law-tasks.json`](../../../data/semantic_coverage/criminal-law-tasks.json)。
