## Environmental Protection Tax Law Art. 29: Commencement

Article 29 of the PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28; the consolidated text retains the original commencement provision) provides that the Law takes effect on 1 January 2018.

Module `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxCommencement`, namespace `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxCommencement`. It does not duplicate existing `EnvironmentalTaxDischarge` and other modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 29 (commencement) | A valid Gregorian date ≥ 2018-01-01 → Art. 29 commencement holds; a valid date before 2018-01-01 → not yet in force; an invalid Gregorian date fails closed as undetermined. | `art29_iff`, `art29_negated_iff`, `art29_edges` |

**Not included.** Specific findings on effective date and commencement, and on the 2025-10-28 second amendment in individual cases, are left to external facts or authoritative interpretation.

**Usage note.** Uses `CnLaw.Kernel.TimePeriod.Ymd` exact Gregorian dates; invalid dates fail closed. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. The original commencement date is 2018-01-01; the 2025-10-28 second amendment does not alter the text of this provision. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxCommencement`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxCommencement.lean --check-downstream` (8 candidates: 8 valid, 0 invalid; 8/8 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_049/articles/第029条.md`; national coverage registration is in [`data/semantic_coverage/environmental-tax-commencement.json`](../../../../data/semantic_coverage/environmental-tax-commencement.json).
