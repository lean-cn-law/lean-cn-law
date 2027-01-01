## Black Soil Protection Law Art. 38: Commencement

Article 38 of the PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01) provides that the Law takes effect on 1 August 2022.

Module `CnLaw.Semantics.Ecology.BlackSoil.Commencement`, namespace `CnLaw.Semantics.BlackSoil.Commencement`. It does not duplicate existing `BlackSoil` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 38 (commencement) | A valid Gregorian date ≥ 2022-08-01 → Art. 38 commencement holds; a valid date before 2022-08-01 → not yet in force; an invalid Gregorian date fails closed as undetermined. | `art38_iff`, `art38_negated_iff`, `art38_edges` |

**Not included.** Specific findings on effective date and commencement and individual application are left to external facts or authoritative interpretation.

**Usage note.** Uses `CnLaw.Kernel.TimePeriod.Ymd` exact Gregorian dates; invalid dates fail closed. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Ecology.BlackSoil.Commencement`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/Commencement.lean --check-downstream` (9 candidates: 9 valid, 0 invalid; 9/9 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_07_021/articles/第038条.md`; national coverage registration is in [`data/semantic_coverage/black-soil-commencement.json`](../../../../data/semantic_coverage/black-soil-commencement.json).
