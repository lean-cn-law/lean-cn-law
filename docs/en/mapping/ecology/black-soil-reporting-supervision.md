## Black Soil Protection Law Art. 28: Reporting to the People's Congress or Its Standing Committee and Accepting Supervision

Article 28 of the PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01) requires people's governments at or above the county level to report black soil protection to the people's congress at the same level or its standing committee and to accept supervision according to law.

Module `CnLaw.Semantics.Ecology.BlackSoil.ReportingAndSupervision`, namespace `CnLaw.Semantics.BlackSoil.ReportingAndSupervision`. It does not duplicate existing `BlackSoil` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 28 | Report black soil protection to same-level people's congress or its standing committee ∧ accept supervision according to law → Art. 28 holds. | `art28_iff`, `art28_negated_iff`, `art28_edges` |

**Not included.** Specific findings on report content/form and supervision procedure are left to external facts or authoritative interpretation.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Ecology.BlackSoil.ReportingAndSupervision`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/ReportingAndSupervision.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_07_021/articles/第028条.md`; national coverage registration is in [`data/semantic_coverage/black-soil-reporting-supervision.json`](../../../../data/semantic_coverage/black-soil-reporting-supervision.json).
