## Consular Privileges Regulations Art. 24: Duties of Persons Enjoying Consular Privileges and Immunities

Article 24 of the PRC Regulations on Consular Privileges and Immunities (`cn_02_019`, adopted and effective 1990-10-30) provides that persons enjoying consular privileges and immunities shall respect PRC laws and regulations, shall not interfere in PRC internal affairs, and shall not use consular premises or members' residences for purposes inconsistent with consular functions.

Module `CnLaw.Semantics.Constitutional.ConsularPrivileges.DutiesOfPersonsEnjoyingPrivileges`, namespace `CnLaw.Semantics.Constitutional.ConsularPrivileges.DutiesOfPersonsEnjoyingPrivileges`. It does not duplicate existing `ConsularPrivileges` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 24 (three duties) | Respect laws ∧ no interference in internal affairs ∧ no inconsistent use of premises/residences → Art. 24 holds. | `art24_duties_iff`, `art24_duties_negated_iff`, `art24_duties_edges` |

**Not included.** Specific findings on respect for laws, non-interference and inconsistent use are left to external facts or authoritative interpretation.

**Usage note.** Art. 24 is a conjunction of three duties; the quotation includes the complete list. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.DutiesOfPersonsEnjoyingPrivileges`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/DutiesOfPersonsEnjoyingPrivileges.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_019/articles/第024条.md`; national coverage registration is in [`data/semantic_coverage/consular-privileges-duties.json`](../../../../data/semantic_coverage/consular-privileges-duties.json).
