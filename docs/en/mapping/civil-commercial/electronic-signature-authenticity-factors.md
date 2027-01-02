## Electronic Signature Law Art. 8: Factors to Consider in Reviewing Authenticity of Data Messages as Evidence

Article 8 of the PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23) lists four factors for reviewing the authenticity of data messages as evidence: reliability of generating/storing/transmitting methods, reliability of content-integrity methods, reliability of sender-identification methods, and other relevant factors.

Module `CnLaw.Semantics.CivilCommercial.ElectronicSignature.AuthenticityFactors`, namespace `CnLaw.Semantics.CivilCommercial.ElectronicSignature.AuthenticityFactors`. It does not duplicate existing `ElectronicSignature` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 8 (authenticity factors) | Methods reliable ∧ integrity methods reliable ∧ sender methods reliable ∧ other factors → Art. 8 holds. | `art8_authenticity_factors_iff`, `art8_authenticity_factors_negated_iff`, `art8_authenticity_factors_edges` |

**Not included.** Specific findings on method reliability and other factors are left to external facts or authoritative interpretation.

**Usage note.** Art. 8 is a conjunction of four factors; the quotation includes the complete list. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.AuthenticityFactors`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/AuthenticityFactors.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; 14/14 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_019/articles/第008条.md`; national coverage registration is in [`data/semantic_coverage/electronic-signature-authenticity-factors.json`](../../../../data/semantic_coverage/electronic-signature-authenticity-factors.json).
