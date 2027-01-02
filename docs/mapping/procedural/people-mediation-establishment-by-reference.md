## 《人民调解法》第三十四条：乡镇街道、社会团体或其他组织参照设立人民调解委员会

《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）第三十四条规定乡镇、街道、社会团体或其他组织根据需要可以参照本法有关规定设立人民调解委员会，调解民间纠纷。

模块 `CnLaw.Semantics.Procedural.PeopleMediation.EstablishmentByReference`，命名空间 `CnLaw.Semantics.Procedural.PeopleMediation.EstablishmentByReference`。与既有 `PeopleMediation` 模块不重复。采用集中版本族 `mediationFamily`（`.enacted2010`）。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第34条（参照设立） | 根据需要参照本法规定设立人民调解委员会 ∧ 调解民间纠纷 → 第34条要求成立。 | `art34_establishment_by_reference_iff`, `art34_establishment_by_reference_negated_iff`, `art34_establishment_by_reference_edges` |

**未纳入本模块。** 设立主体、根据需要、参照设立及调解民间纠纷的具体认定，均由外部事实或有权解释核定；“可以”为授权性规范。

**适用说明。** 第34条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.PeopleMediation.EstablishmentByReference`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/EstablishmentByReference.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_09_009/articles/第034条.md`；全国覆盖登记见 [`data/semantic_coverage/people-mediation-establishment-by-reference.json`](../../../data/semantic_coverage/people-mediation-establishment-by-reference.json)。
