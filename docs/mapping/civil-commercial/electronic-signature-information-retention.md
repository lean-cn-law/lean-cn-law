## 《电子签名法》第二十四条：认证相关信息保存及至少五年保存期限

《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）第二十四条规定电子认证服务提供者应当妥善保存认证相关信息，信息保存期限至少为电子签名认证证书失效后五年。

模块 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.InformationRetention`，命名空间 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.InformationRetention`。与既有 `ElectronicSignature` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第24条（信息保存五年） | 妥善保存认证相关信息 ∧ 保存期限至少证书失效后五年（`retentionYearsAfterCertificateInvalidation ≥ 5`）→ 第24条要求成立。 | `art24_information_retention_iff`, `art24_information_retention_negated_iff`, `art24_information_retention_edges` |

**未纳入本模块。** 妥善保存及保存期限起算点的具体认定，均由外部事实或有权解释核定。

**数值建模。** 保存期限以精确 `Nat` 年数 `retentionYearsAfterCertificateInvalidation` 建模，条件 `5 ≤ 年数`（含第五年），边界覆盖第五年成立、第四年否定、第六年成立。

**适用说明。** 第24条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.InformationRetention`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/InformationRetention.lean --check-downstream`（生成 9 个候选：9 有效、0 无效；拦截 9/9，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_019/articles/第024条.md`；全国覆盖登记见 [`data/semantic_coverage/electronic-signature-information-retention.json`](../../../data/semantic_coverage/electronic-signature-information-retention.json)。
