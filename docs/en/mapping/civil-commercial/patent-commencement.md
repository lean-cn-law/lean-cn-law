## Patent Law Art. 82: Commencement

Article 82 of the PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01; the consolidated text retains the original commencement provision) provides that the Law takes effect on 1 April 1985.

Module `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentCommencement`, namespace `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentCommencement`. It does not duplicate existing `Patent*` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 82 (commencement) | A valid Gregorian date ≥ 1985-04-01 → Art. 82 commencement holds; a valid date before 1985-04-01 → not yet in force; an invalid Gregorian date fails closed as undetermined. | `art82_iff`, `art82_negated_iff`, `art82_edges` |

**Not included.** Specific findings on effective date and commencement, and on the 2020-10-17 amendment effective 2021-06-01 in individual cases, are left to external facts or authoritative interpretation.

**Usage note.** Uses `CnLaw.Kernel.TimePeriod.Ymd` exact Gregorian dates; invalid dates fail closed. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. The original commencement date is 1985-04-01; the 2020-10-17 amendment does not alter the text of this provision. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentCommencement`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentCommencement.lean --check-downstream` (9 candidates: 9 valid, 0 invalid; 9/9 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_003/articles/第082条.md`; national coverage registration is in [`data/semantic_coverage/patent-commencement.json`](../../../../data/semantic_coverage/patent-commencement.json).
