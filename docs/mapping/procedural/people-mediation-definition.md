## 《人民调解法》第二条：人民调解的定义

《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）第二条规定人民调解是指人民调解委员会通过说服、疏导等方法，促使当事人在平等协商基础上自愿达成调解协议，解决民间纠纷的活动。

模块 `CnLaw.Semantics.Procedural.PeopleMediation.Definition`，命名空间 `CnLaw.Semantics.Procedural.PeopleMediation.Definition`。与既有 `PeopleMediation` 模块不重复。采用集中版本族 `mediationFamily`（`.enacted2010`）。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第2条（人民调解定义） | 说服疏导等方法 ∧ 平等协商自愿达成协议 ∧ 解决民间纠纷 → 第2条定义要求成立。 | `art2_definition_iff`, `art2_definition_negated_iff`, `art2_definition_edges` |

**未纳入本模块。** 人民调解委员会、说服疏导方法、平等协商自愿协议及民间纠纷的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第2条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.PeopleMediation.Definition`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/Definition.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_09_009/articles/第002条.md`；全国覆盖登记见 [`data/semantic_coverage/people-mediation-definition.json`](../../../data/semantic_coverage/people-mediation-definition.json)。
