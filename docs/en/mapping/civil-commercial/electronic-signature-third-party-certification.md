## Electronic Signature Law Art. 16: Third-Party Certification Services for Electronic Signatures

Article 16 of the PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23) provides that where an electronic signature requires third-party certification, certification services are provided by lawfully established electronic certification service providers.

Module `CnLaw.Semantics.CivilCommercial.ElectronicSignature.ThirdPartyCertification`, namespace `CnLaw.Semantics.CivilCommercial.ElectronicSignature.ThirdPartyCertification`. It does not duplicate existing `ElectronicSignature` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 16 (third-party certification) | Not require third-party certification ∨ certification provided by lawfully established provider → Art. 16 holds. | `art16_third_party_certification_iff`, `art16_third_party_certification_negated_iff`, `art16_third_party_certification_edges` |

**Not included.** Specific findings on whether certification is required and lawful establishment of providers are left to external facts or authoritative interpretation.

**Usage note.** Art. 16 is conditional. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.ThirdPartyCertification`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/ThirdPartyCertification.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_019/articles/第016条.md`; national coverage registration is in [`data/semantic_coverage/electronic-signature-third-party-certification.json`](../../../../data/semantic_coverage/electronic-signature-third-party-certification.json).
