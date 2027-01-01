## Diplomatic Privileges Regulations Art. 19: Entry of Self-Use Firearms and Ammunition by Embassies and Personnel

Article 19 of the PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05) provides that entry of self-use firearms and ammunition by embassies and embassy personnel requires approval of the PRC Government and must be handled in accordance with relevant PRC Government rules.

Module `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FirearmsAndAmmunition`, namespace `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FirearmsAndAmmunition`. It does not duplicate existing `DiplomaticPrivileges` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 19 (entry of firearms and ammunition) | Embassy or personnel carry self-use firearms/ammunition into PRC ∧ approved by PRC Government ∧ handled per relevant rules → Art. 19 holds. | `art19_firearms_and_ammunition_iff`, `art19_firearms_and_ammunition_negated_iff`, `art19_firearms_and_ammunition_edges` |

**Not included.** Specific findings on self-use firearms/ammunition, PRC Government approval and handling under relevant rules are left to external facts or authoritative interpretation.

**Usage note.** Art. 19 is a conjunction of three requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FirearmsAndAmmunition`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/FirearmsAndAmmunition.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_011/articles/第019条.md`; national coverage registration is in [`data/semantic_coverage/diplomatic-privileges-firearms-ammunition.json`](../../../../data/semantic_coverage/diplomatic-privileges-firearms-ammunition.json).
