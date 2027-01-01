## 《人民调解法》第七条：人民调解委员会的群众性组织性质

《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）第七条：人民调解委员会是依法设立的调解民间纠纷的群众性组织。

模块 `CnLaw.Semantics.Procedural.PeopleMediation.Nature`，命名空间 `CnLaw.Semantics.Procedural.PeopleMediation.Nature`。既有 `CnLaw.Semantics.PeopleMediation.Organization` 以组织类别与行动词汇建模第7条；本模块以 `FactStatus` 三要件并补全国覆盖登记，不重复其组织类型模型。采用集中版本族 `mediationFamily`（`.enacted2010`）。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第7条（群众性组织性质） | 依法设立 ∧ 调解民间纠纷 ∧ 群众性组织 → 第7条性质要求成立。 | `art7_nature_iff`, `art7_nature_negated_iff`, `art7_nature_edges` |

**未纳入本模块。** 依法设立、调解民间纠纷及群众性组织的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第7条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.PeopleMediation.Nature`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/Nature.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_09_009/articles/第007条.md`；全国覆盖登记见 [`data/semantic_coverage/people-mediation-nature.json`](../../../data/semantic_coverage/people-mediation-nature.json)。
