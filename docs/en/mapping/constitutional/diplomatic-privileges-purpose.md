## Diplomatic Privileges and Immunities Regulations Art. 1: Legislative Purpose

Article 1 of the PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05) provides that these Regulations are enacted to determine the diplomatic privileges and immunities of foreign embassies and embassy personnel in China and to facilitate foreign embassies' effective performance of their functions on behalf of their States.

Module `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Purpose`, namespace `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Purpose`. It does not duplicate existing `DiplomaticPrivileges` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 1 (legislative purpose) | Determines diplomatic privileges and immunities of foreign embassies and personnel ∧ facilitates effective performance of functions → Art. 1 holds. | `art1_purpose_iff`, `art1_purpose_negated_iff`, `art1_purpose_edges` |

**Not included.** Realisation and specific findings on the two purposes are left to external facts or authoritative interpretation.

**Usage note.** Art. 1 is a conjunction of two purposes. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Purpose`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/Purpose.lean --check-downstream` (5 candidates: 5 valid, 0 invalid; 5/5 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_011/articles/第001条.md`; national coverage registration is in [`data/semantic_coverage/diplomatic-privileges-purpose.json`](../../../../data/semantic_coverage/diplomatic-privileges-purpose.json).
