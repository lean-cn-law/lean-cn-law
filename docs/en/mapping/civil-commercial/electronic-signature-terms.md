## Electronic Signature Law Art. 34: Definitions of Electronic Signatory, Relying Party, Certificate, Creation Data and Verification Data

Article 34 of the PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23) defines five terms: electronic signatory, electronic signature relying party, electronic signature certificate, electronic signature creation data and electronic signature verification data.

Module `CnLaw.Semantics.CivilCommercial.ElectronicSignature.Terms`, namespace `CnLaw.Semantics.CivilCommercial.ElectronicSignature.Terms`. It does not duplicate existing `ElectronicSignature` modules or the separate Art. 2 definitions module.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 34 (five definitions) | All five definitions match this Article → Art. 34 holds; negated if any does not. | `art34_terms_iff`, `art34_terms_negated_iff`, `art34_terms_edges` |

**Not included.** Specific findings on the five terms are left to external facts or authoritative interpretation.

**Usage note.** Art. 34 is modeled as a conjunction of five definitions; the quotation includes the complete list. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.Terms`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/Terms.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; 18/18 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_019/articles/第034条.md`; national coverage registration is in [`data/semantic_coverage/electronic-signature-terms.json`](../../../../data/semantic_coverage/electronic-signature-terms.json).
