## 《电子签名法》第二十一条：电子签名认证证书准确无误及七项载明内容

《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）第二十一条规定电子认证服务提供者签发的电子签名认证证书应当准确无误，并载明七项内容。

模块 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.CertificateContents`，命名空间 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.CertificateContents`。与既有 `ElectronicSignature` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第21条（证书准确性） | 证书准确无误 → 准确性要求成立。 | `art21_certificate_accuracy_iff`, `art21_certificate_accuracy_negated_iff`, `art21_certificate_accuracy_edges` |
| 第21条（七项载明内容） | 载明第(一)至(七)项全部内容 → 内容要求成立。 | `art21_certificate_contents_iff`, `art21_certificate_contents_negated_iff`, `art21_certificate_contents_edges` |

**未纳入本模块。** 证书准确性及七项内容的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分准确性与内容建模，引文含完整列举项。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.CertificateContents`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/CertificateContents.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_019/articles/第021条.md`；全国覆盖登记见 [`data/semantic_coverage/electronic-signature-certificate-contents.json`](../../../data/semantic_coverage/electronic-signature-certificate-contents.json)。
