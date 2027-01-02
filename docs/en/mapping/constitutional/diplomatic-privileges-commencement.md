## Diplomatic Privileges Regulations Art. 29: Commencement

Article 29 of the PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05) provides that the Regulations take effect on the date of promulgation.

Module `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Commencement`, namespace `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Commencement`. It does not duplicate existing `DiplomaticPrivileges` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 29 (commencement) | Effective date is promulgation date (1986-09-05) ∧ takes effect on promulgation date → Art. 29 holds. | `art29_commencement_iff`, `art29_commencement_negated_iff`, `art29_commencement_edges` |

**Not included.** Specific findings on promulgation date and taking effect are left to external facts or authoritative interpretation; the promulgation date follows the edition/effective fields of the source data.

**Usage note.** Uses `CnLaw.Kernel.TimePeriod.Ymd` exact Gregorian dates; invalid dates fail closed. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Commencement`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/Commencement.lean --check-downstream` (15 candidates: 15 valid, 0 invalid; 15/15 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_011/articles/第029条.md`; national coverage registration is in [`data/semantic_coverage/diplomatic-privileges-commencement.json`](../../../../data/semantic_coverage/diplomatic-privileges-commencement.json).
