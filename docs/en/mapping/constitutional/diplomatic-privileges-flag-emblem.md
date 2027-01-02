## Diplomatic Privileges Regulations Art. 3: Use of Sending-State Flag or Emblem on Embassy Premises and Head of Mission's Vehicles

Article 3 of the PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05) provides that the embassy and its head of mission have the right to use the sending State's national flag or emblem on the embassy premises and the vehicles of the head of mission.

Module `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FlagAndEmblemUse`, namespace `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FlagAndEmblemUse`. It does not duplicate existing `DiplomaticPrivileges` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 3 (flag and emblem use) | Uses sending-State flag or emblem ∧ on embassy premises and head of mission's vehicles → Art. 3 holds. | `art3_flag_and_emblem_use_iff`, `art3_flag_and_emblem_use_negated_iff`, `art3_flag_and_emblem_use_edges` |

**Not included.** Specific findings on flag/emblem use, embassy premises and head of mission's vehicles are left to external facts or authoritative interpretation.

**Usage note.** Art. 3 is a conjunction of two requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FlagAndEmblemUse`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/FlagAndEmblemUse.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_011/articles/第003条.md`; national coverage registration is in [`data/semantic_coverage/diplomatic-privileges-flag-emblem.json`](../../../../data/semantic_coverage/diplomatic-privileges-flag-emblem.json).
