## Black Soil Protection Law Art. 26: Assessment of Black Soil Protection Responsibilities

Article 26 of the PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01) provides that the State Council assesses the implementation of black soil protection responsibilities by the governments of the four provincial regions and includes black soil protection in cultivated land protection responsibility objectives.

Module `CnLaw.Semantics.Ecology.BlackSoil.AccountabilityAssessment`, namespace `CnLaw.Semantics.BlackSoil.AccountabilityAssessment`. It does not duplicate existing `BlackSoil` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 26 | State Council assesses four provincial governments' implementation of black soil protection responsibilities ∧ includes black soil protection in cultivated land protection responsibility objectives → Art. 26 holds. | `art26_iff`, `art26_negated_iff`, `art26_edges` |

**Not included.** Specific findings on assessment results, responsibility implementation and cultivated land protection responsibility objectives are left to external facts or authoritative interpretation.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Ecology.BlackSoil.AccountabilityAssessment`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/AccountabilityAssessment.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_07_021/articles/第026条.md`; national coverage registration is in [`data/semantic_coverage/black-soil-accountability-assessment.json`](../../../../data/semantic_coverage/black-soil-accountability-assessment.json).
