## 《人民调解法》第十一条：调解工作制度、听取群众意见与接受群众监督

《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）第十一条规定人民调解委员会应当建立健全各项调解工作制度，听取群众意见，接受群众监督。

模块 `CnLaw.Semantics.Procedural.PeopleMediation.WorkSystemsAndSupervision`，命名空间 `CnLaw.Semantics.Procedural.PeopleMediation.WorkSystemsAndSupervision`。与既有 `PeopleMediation` 模块不重复。采用集中版本族 `mediationFamily`（`.enacted2010`）。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第11条（工作制度与群众监督） | 建立健全工作制度 ∧ 听取群众意见 ∧ 接受群众监督 → 第11条要求成立。 | `art11_work_systems_and_supervision_iff`, `art11_work_systems_and_supervision_negated_iff`, `art11_work_systems_and_supervision_edges` |

**未纳入本模块。** 工作制度、听取意见及接受监督的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第11条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.PeopleMediation.WorkSystemsAndSupervision`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/WorkSystemsAndSupervision.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_09_009/articles/第011条.md`；全国覆盖登记见 [`data/semantic_coverage/people-mediation-work-systems-supervision.json`](../../../data/semantic_coverage/people-mediation-work-systems-supervision.json)。
