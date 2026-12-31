## 《国籍法》第三条：不承认双重国籍

《中华人民共和国国籍法》（cn_02_005，1980-09-10 公布施行）第三条：中华人民共和国不承认中国公民具有双重国籍。

模块 `CnLaw.Semantics.Constitutional.PublicOffice.NationalityNoDualNationality`，命名空间 `CnLaw.Semantics.Constitutional.PublicOffice.NationalityNoDualNationality`。与既有 `Nationality` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第3条（不承认双重国籍） | 中国公民 ∧ 中华人民共和国不承认中国公民具有双重国籍 → 第3条要求成立。 | `art3_no_dual_nationality_iff`, `art3_no_dual_nationality_negated_iff`, `art3_no_dual_nationality_edges` |

**未纳入本模块。** 中国公民身份与双重国籍认定的具体认定，均由外部规范或事实核定。

**适用说明。** 第3条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityNoDualNationality`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.PublicOffice.NationalityNoDualNationality.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_005/articles/第003条.md`；全国覆盖登记见 [`data/semantic_coverage/nationality-no-dual-nationality.json`](../../../data/semantic_coverage/nationality-no-dual-nationality.json)。
