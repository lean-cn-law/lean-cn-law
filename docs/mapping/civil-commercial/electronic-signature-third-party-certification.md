## 《电子签名法》第十六条：电子签名第三方认证服务

《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）第十六条规定电子签名需要第三方认证的，由依法设立的电子认证服务提供者提供认证服务。

模块 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.ThirdPartyCertification`，命名空间 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.ThirdPartyCertification`。与既有 `ElectronicSignature` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第16条（第三方认证） | 不需要第三方认证 ∨ 由依法设立电子认证服务提供者提供认证服务 → 第16条要求成立。 | `art16_third_party_certification_iff`, `art16_third_party_certification_negated_iff`, `art16_third_party_certification_edges` |

**未纳入本模块。** 是否需要第三方认证及服务提供者是否依法设立的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第16条为条件式。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.ThirdPartyCertification`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/ThirdPartyCertification.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_019/articles/第016条.md`；全国覆盖登记见 [`data/semantic_coverage/electronic-signature-third-party-certification.json`](../../../data/semantic_coverage/electronic-signature-third-party-certification.json)。
