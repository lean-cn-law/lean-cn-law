## Consular Privileges Regulations Art. 3: Use of Sending State Flag or Emblem by Consular Posts and Heads

Article 3 of the PRC Regulations on Consular Privileges and Immunities (`cn_02_019`, adopted and effective 1990-10-30) provides that consular posts and their heads have the right to display the sending State's flag or emblem on consular premises, the residence of the head, and the means of transport used by the head in the performance of official functions.

Module `CnLaw.Semantics.Constitutional.ConsularPrivileges.FlagAndEmblem`, namespace `CnLaw.Semantics.Constitutional.ConsularPrivileges.FlagAndEmblem`. It does not duplicate existing `ConsularPrivileges` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 3 (flag and emblem right) | Consular post and head entitled to use sending-State flag or emblem on premises, residence and vehicle → Art. 3 holds. | `art3_flag_and_emblem_iff`, `art3_flag_and_emblem_negated_iff`, `art3_flag_and_emblem_edges` |

**Not included.** Specific findings on consular premises, residence, vehicle and flag/emblem rights are left to external facts or authoritative interpretation.

**Usage note.** Art. 3 has a single requirement. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.FlagAndEmblem`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/FlagAndEmblem.lean --check-downstream` (2 candidates: 2 valid, 0 invalid; 2/2 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_019/articles/第003条.md`; national coverage registration is in [`data/semantic_coverage/consular-privileges-flag-emblem.json`](../../../../data/semantic_coverage/consular-privileges-flag-emblem.json).
