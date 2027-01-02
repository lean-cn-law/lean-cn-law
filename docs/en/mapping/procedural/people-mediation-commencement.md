## People's Mediation Law Art. 35: Commencement

Article 35 of the PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01) provides that the Law takes effect on 1 January 2011.

Module `CnLaw.Semantics.Procedural.PeopleMediation.Commencement`, namespace `CnLaw.Semantics.Procedural.PeopleMediation.Commencement`. It does not duplicate existing `PeopleMediation` modules and uses the centralized `mediationFamily` edition family (`.enacted2010`).

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 35 (commencement) | Effective date is 2011-01-01 ∧ Law takes effect on 2011-01-01 → Art. 35 holds. | `art35_commencement_iff`, `art35_commencement_negated_iff`, `art35_commencement_edges` |

**Not included.** Specific findings on effective date and taking effect are left to external facts or authoritative interpretation; the effective date follows the text and source data `effective` field (2011-01-01).

**Usage note.** Uses `CnLaw.Kernel.TimePeriod.Ymd` exact Gregorian dates; invalid dates fail closed. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Procedural.PeopleMediation.Commencement`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/Commencement.lean --check-downstream` (13 candidates: 13 valid, 0 invalid; 13/13 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_09_009/articles/第035条.md`; national coverage registration is in [`data/semantic_coverage/people-mediation-commencement.json`](../../../../data/semantic_coverage/people-mediation-commencement.json).
