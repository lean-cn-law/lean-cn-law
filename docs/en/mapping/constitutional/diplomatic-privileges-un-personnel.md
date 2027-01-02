## Diplomatic Privileges Regulations Art. 24: Treatment of Representatives and Personnel of UN and Specialized Agency Meetings

Article 24 of the PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05) provides that the treatment of foreign representatives attending international conferences of the United Nations and its specialized agencies in China, UN officials and experts temporarily in China, and UN representative offices and personnel in China is governed by international conventions joined by China and agreements with relevant international organisations.

Module `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.UNMeetingsAndPersonnel`, namespace `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.UNMeetingsAndPersonnel`. It does not duplicate existing `DiplomaticPrivileges` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 24 (UN personnel treatment) | Within the listed categories ∧ treatment per conventions joined by China and relevant agreements → Art. 24 holds. | `art24_un_meetings_and_personnel_iff`, `art24_un_meetings_and_personnel_negated_iff`, `art24_un_meetings_and_personnel_edges` |

**Not included.** Specific findings on UN personnel categories, relevant conventions and agreements are left to external facts or authoritative interpretation.

**Usage note.** Art. 24 is a conjunction of two requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.UNMeetingsAndPersonnel`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/UNMeetingsAndPersonnel.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_011/articles/第024条.md`; national coverage registration is in [`data/semantic_coverage/diplomatic-privileges-un-personnel.json`](../../../../data/semantic_coverage/diplomatic-privileges-un-personnel.json).
