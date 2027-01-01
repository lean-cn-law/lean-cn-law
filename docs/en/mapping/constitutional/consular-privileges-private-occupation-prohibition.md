## Consular Privileges Regulations Art. 25: Prohibition on Private Occupations and Business Activities Outside Functions

Article 25 of the PRC Regulations on Consular Privileges and Immunities (`cn_02_019`, adopted and effective 1990-10-30) provides that consular officers shall not engage in any occupation or commercial activity outside their functions for private profit within the territory of the PRC.

Module `CnLaw.Semantics.Constitutional.ConsularPrivileges.PrivateOccupationProhibition`, namespace `CnLaw.Semantics.Constitutional.ConsularPrivileges.PrivateOccupationProhibition`. It does not duplicate existing `ConsularPrivileges` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 25 (prohibition) | Consular officer not engage in private occupation/business outside functions → Art. 25 holds. | `art25_private_occupation_prohibition_iff`, `art25_private_occupation_prohibition_negated_iff`, `art25_private_occupation_prohibition_edges` |

**Not included.** Specific findings on consular status, scope of functions and private occupation/business are left to external facts or authoritative interpretation.

**Usage note.** Art. 25 has a single requirement. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.PrivateOccupationProhibition`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/PrivateOccupationProhibition.lean --check-downstream` (2 candidates: 2 valid, 0 invalid; 2/2 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_019/articles/第025条.md`; national coverage registration is in [`data/semantic_coverage/consular-privileges-private-occupation-prohibition.json`](../../../../data/semantic_coverage/consular-privileges-private-occupation-prohibition.json).
