## Diplomatic Privileges Regulations Art. 7: Freedom of Movement and Travel of Embassy Personnel

Article 7 of the PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05) provides that embassy personnel enjoy freedom of movement and travel within the territory of the PRC, except for areas whose entry is prohibited or restricted by the PRC Government.

Module `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FreedomOfMovement`, namespace `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FreedomOfMovement`. It does not duplicate existing `DiplomaticPrivileges` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 7 (freedom of movement and travel) | Embassy personnel have freedom of movement and travel in PRC ∧ not within prohibited or restricted areas → Art. 7 holds. | `art7_freedom_of_movement_iff`, `art7_freedom_of_movement_negated_iff`, `art7_freedom_of_movement_edges` |

**Not included.** Specific findings on embassy personnel, movement and travel, and prohibited or restricted areas are left to external facts or authoritative interpretation.

**Usage note.** Art. 7 combines the freedom with an exclusion of restricted areas. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FreedomOfMovement`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/FreedomOfMovement.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_011/articles/第007条.md`; national coverage registration is in [`data/semantic_coverage/diplomatic-privileges-freedom-movement.json`](../../../../data/semantic_coverage/diplomatic-privileges-freedom-movement.json).
