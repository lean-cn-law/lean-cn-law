## 《电子签名法》第二十六条：境外电子认证服务提供者证书的同等法律效力

《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）第二十六条规定经国务院信息产业主管部门根据有关协议或对等原则核准后，境外电子认证服务提供者在境外签发的证书与境内依法设立提供者签发的证书具有同等法律效力。

模块 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.OverseasCertificateRecognition`，命名空间 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.OverseasCertificateRecognition`。与既有 `ElectronicSignature` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第26条（境外证书同等效力） | 未经核准 ∨ 境外证书与境内证书具有同等法律效力 → 第26条要求成立。 | `art26_overseas_certificate_recognition_iff`, `art26_overseas_certificate_recognition_negated_iff`, `art26_overseas_certificate_recognition_edges` |

**未纳入本模块。** 核准、协议或对等原则及同等法律效力的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第26条为条件式。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.OverseasCertificateRecognition`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/OverseasCertificateRecognition.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_019/articles/第026条.md`；全国覆盖登记见 [`data/semantic_coverage/electronic-signature-overseas-recognition.json`](../../../data/semantic_coverage/electronic-signature-overseas-recognition.json)。
