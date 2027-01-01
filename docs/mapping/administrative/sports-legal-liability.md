## 《体育法》第一百一十九条：民事、治安与刑事责任

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第一百一十九条：违反本法规定，造成财产损失或者其他损害的，依法承担民事责任；构成违反治安管理行为的，由公安机关依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。

模块 `CnLaw.Semantics.Administrative.Sports.LegalLiability`，命名空间 `CnLaw.Semantics.Administrative.Sports.LegalLiability`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第119条（民事责任分支） | 违反本法规定造成财产损失或其他损害 ∧ 依法承担民事责任 → 分支成立。 | `art119_civil_liability_iff`, `art119_civil_liability_negated_iff`, `art119_civil_liability_edges` |
| 第119条（治安责任分支） | 构成违反治安管理行为 ∧ 公安机关依法给予治安管理处罚 → 分支成立。 | `art119_public_security_liability_iff`, `art119_public_security_liability_negated_iff`, `art119_public_security_liability_edges` |
| 第119条（刑事责任分支） | 构成犯罪 ∧ 依法追究刑事责任 → 分支成立。 | `art119_criminal_liability_iff`, `art119_criminal_liability_negated_iff`, `art119_criminal_liability_edges` |

**未纳入本模块。** 违反本法、损害、违反治安管理行为与构成犯罪的认定，均由外部规范或事实核定。

**适用说明。** 第119条分三个独立责任分支核验，不作三分支同时成立的合取。各分支模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.LegalLiability`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.LegalLiability.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第119条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-legal-liability.json`](../../../data/semantic_coverage/sports-legal-liability.json)。
