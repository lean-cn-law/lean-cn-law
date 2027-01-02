## Electronic Signature Law Art. 21: Accuracy of Electronic Signature Certificates and Seven Required Contents

Article 21 of the PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23) requires electronic signature certificates issued by electronic certification service providers to be accurate and error-free and to state seven items.

Module `CnLaw.Semantics.CivilCommercial.ElectronicSignature.CertificateContents`, namespace `CnLaw.Semantics.CivilCommercial.ElectronicSignature.CertificateContents`. It does not duplicate existing `ElectronicSignature` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 21 (accuracy) | Certificate accurate and error-free → accuracy holds. | `art21_certificate_accuracy_iff`, `art21_certificate_accuracy_negated_iff`, `art21_certificate_accuracy_edges` |
| Art. 21 (seven contents) | States all items (1)–(7) → content requirement holds. | `art21_certificate_contents_iff`, `art21_certificate_contents_negated_iff`, `art21_certificate_contents_edges` |

**Not included.** Specific findings on accuracy and the seven contents are left to external facts or authoritative interpretation.

**Usage note.** Modeled by accuracy and contents; the quotation includes the complete list. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.CertificateContents`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/CertificateContents.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_019/articles/第021条.md`; national coverage registration is in [`data/semantic_coverage/electronic-signature-certificate-contents.json`](../../../../data/semantic_coverage/electronic-signature-certificate-contents.json).
