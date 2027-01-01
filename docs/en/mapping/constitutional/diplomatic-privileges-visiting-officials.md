## Diplomatic Privileges Regulations Art. 23: Visiting Foreign Heads of State, Heads of Government, Foreign Ministers and Equivalent Officials

Article 23 of the PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05) provides that visiting foreign heads of State, heads of government, foreign ministers and other officials of equivalent status enjoy the privileges and immunities under these Regulations.

Module `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.VisitingHighOfficials`, namespace `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.VisitingHighOfficials`. It does not duplicate existing `DiplomaticPrivileges` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 23 (visiting high officials) | Visiting head of State, head of government, foreign minister or equivalent ∧ enjoys privileges and immunities under Regulations → Art. 23 holds. | `art23_visiting_high_officials_iff`, `art23_visiting_high_officials_negated_iff`, `art23_visiting_high_officials_edges` |

**Not included.** Specific findings on status of visiting high officials and enjoyment of privileges and immunities are left to external facts or authoritative interpretation.

**Usage note.** Art. 23 is a conjunction of two requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.VisitingHighOfficials`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/VisitingHighOfficials.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_011/articles/第023条.md`; national coverage registration is in [`data/semantic_coverage/diplomatic-privileges-visiting-officials.json`](../../../../data/semantic_coverage/diplomatic-privileges-visiting-officials.json).
