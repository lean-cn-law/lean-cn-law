## Electronic Signature Law Art. 26: Equal Legal Effect of Certificates Issued by Overseas Electronic Certification Service Providers

Article 26 of the PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23) provides that, upon approval by the State Council information industry department under relevant agreements or reciprocity, electronic signature certificates issued abroad by overseas providers have the same legal effect as certificates issued by providers established under this Law.

Module `CnLaw.Semantics.CivilCommercial.ElectronicSignature.OverseasCertificateRecognition`, namespace `CnLaw.Semantics.CivilCommercial.ElectronicSignature.OverseasCertificateRecognition`. It does not duplicate existing `ElectronicSignature` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 26 (overseas certificate recognition) | Not approved ∨ overseas certificate has same legal effect as domestic certificate → Art. 26 holds. | `art26_overseas_certificate_recognition_iff`, `art26_overseas_certificate_recognition_negated_iff`, `art26_overseas_certificate_recognition_edges` |

**Not included.** Specific findings on approval, agreements/reciprocity and equal legal effect are left to external facts or authoritative interpretation.

**Usage note.** Art. 26 is conditional. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.OverseasCertificateRecognition`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/OverseasCertificateRecognition.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_019/articles/第026条.md`; national coverage registration is in [`data/semantic_coverage/electronic-signature-overseas-recognition.json`](../../../../data/semantic_coverage/electronic-signature-overseas-recognition.json).
