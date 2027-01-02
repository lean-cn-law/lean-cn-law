## 《国籍法》第十七条：公布前取得或丧失国籍继续有效

《中华人民共和国国籍法》（cn_02_005，1980-09-10 公布施行）第十七条：本法公布前，已经取得中国国籍的或已经丧失中国国籍的，继续有效。

模块 `CnLaw.Semantics.Constitutional.PublicOffice.NationalityTransitionalValidity`，命名空间 `CnLaw.Semantics.Constitutional.PublicOffice.NationalityTransitionalValidity`。与既有 `Nationality` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第17条（过渡效力） | 公布前已取得或已丧失中国国籍 ∧ 继续有效 → 第17条要求成立。 | `art17_transitional_validity_iff`, `art17_transitional_validity_negated_iff`, `art17_transitional_validity_edges` |

**未纳入本模块。** 公布前取得或丧失国籍与继续有效的具体认定，均由外部规范或事实核定。

**适用说明。** 第17条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityTransitionalValidity`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.PublicOffice.NationalityTransitionalValidity.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_005/articles/第017条.md`；全国覆盖登记见 [`data/semantic_coverage/nationality-transitional-validity.json`](../../../data/semantic_coverage/nationality-transitional-validity.json)。
