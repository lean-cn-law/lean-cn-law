## 《人民调解法》第一条：立法目的

《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）第一条规定立法目的：完善人民调解制度、规范人民调解活动、及时解决民间纠纷、维护社会和谐稳定。

模块 `CnLaw.Semantics.Procedural.PeopleMediation.Purpose`，命名空间 `CnLaw.Semantics.Procedural.PeopleMediation.Purpose`。与既有 `PeopleMediation` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第1条（四项目的） | 完善制度 ∧ 规范活动 ∧ 及时解决纠纷 ∧ 维护稳定 → 第1条目的要求成立。 | `art1_purpose_iff`, `art1_purpose_negated_iff`, `art1_purpose_edges` |

**未纳入本模块。** 四项目的的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第1条为四项目的合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.PeopleMediation.Purpose`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/Purpose.lean --check-downstream`（生成 13 个候选：13 有效、0 无效；拦截 13/13，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_09_009/articles/第001条.md`；全国覆盖登记见 [`data/semantic_coverage/people-mediation-purpose.json`](../../../data/semantic_coverage/people-mediation-purpose.json)。
