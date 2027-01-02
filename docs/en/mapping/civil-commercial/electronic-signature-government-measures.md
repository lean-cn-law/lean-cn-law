## Electronic Signature Law Art. 35: Specific Measures for Using Electronic Signatures/Data Messages in Governmental and Other Social Activities

Article 35 of the PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23) provides that the State Council or departments prescribed by the State Council may formulate specific measures under this Law for using electronic signatures and data messages in governmental and other social activities.

Module `CnLaw.Semantics.CivilCommercial.ElectronicSignature.GovernmentElectronicSignatureMeasures`, namespace `CnLaw.Semantics.CivilCommercial.ElectronicSignature.GovernmentElectronicSignatureMeasures`. It does not duplicate existing `ElectronicSignature` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 35 (governmental measures) | State Council or prescribed departments formulate measures per Law → Art. 35 holds. | `art35_government_measures_iff`, `art35_government_measures_negated_iff`, `art35_government_measures_edges` |

**Not included.** Specific findings on formulating bodies and content of measures are left to external facts or authoritative interpretation; "may" is permissive.

**Usage note.** Art. 35 has a single requirement. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.GovernmentElectronicSignatureMeasures`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/GovernmentElectronicSignatureMeasures.lean --check-downstream` (2 candidates: 2 valid, 0 invalid; 2/2 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_019/articles/第035条.md`; national coverage registration is in [`data/semantic_coverage/electronic-signature-government-measures.json`](../../../../data/semantic_coverage/electronic-signature-government-measures.json).
