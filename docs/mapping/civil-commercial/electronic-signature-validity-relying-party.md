## 《电子签名法》第二十二条：证书有效期内完整准确及依赖方可证实了解

《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）第二十二条规定电子认证服务提供者保证证书内容在有效期内完整准确，并保证依赖方能够证实或了解证书内容及其他有关事项。

模块 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.ValidityAndRelyingPartyAccess`，命名空间 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.ValidityAndRelyingPartyAccess`。与既有 `ElectronicSignature` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第22条（有效期内完整准确与依赖方） | 保证有效期内完整准确 ∧ 保证依赖方可证实了解 → 第22条要求成立。 | `art22_validity_and_relying_party_access_iff`, `art22_validity_and_relying_party_access_negated_iff`, `art22_validity_and_relying_party_access_edges` |

**未纳入本模块。** 有效期内完整准确及依赖方可证实了解的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第22条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.ValidityAndRelyingPartyAccess`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/ValidityAndRelyingPartyAccess.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_019/articles/第022条.md`；全国覆盖登记见 [`data/semantic_coverage/electronic-signature-validity-relying-party.json`](../../../data/semantic_coverage/electronic-signature-validity-relying-party.json)。
