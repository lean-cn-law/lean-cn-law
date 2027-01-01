## Consular Privileges Regulations Art. 28: Definitions

Article 28 of the PRC Regulations on Consular Privileges and Immunities (`cn_02_019`, adopted and effective 1990-10-30) defines nine terms: consular post, consular district, head of consular post, consular officer, consular administrative and technical staff, consular service staff, members of consular posts, private service staff, and consular premises.

Module `CnLaw.Semantics.Constitutional.ConsularPrivileges.Definitions`, namespace `CnLaw.Semantics.Constitutional.ConsularPrivileges.Definitions`. It does not duplicate existing `ConsularPrivileges` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 28 (nine definitions) | All nine definitions match this Article → Art. 28 holds; negated if any does not. | `art28_definitions_iff`, `art28_definitions_negated_iff`, `art28_definitions_edges` |

**Not included.** Specific findings on categories of posts, consular districts, personnel scope and composition of premises are left to external facts or authoritative interpretation.

**Usage note.** Art. 28 is modeled as a conjunction of nine definitions; the quotation includes the complete list. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.Definitions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/Definitions.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_019/articles/第028条.md`; national coverage registration is in [`data/semantic_coverage/consular-privileges-definitions.json`](../../../../data/semantic_coverage/consular-privileges-definitions.json).
