## Consular Privileges Regulations Art. 1: Purpose

Article 1 of the PRC Regulations on Consular Privileges and Immunities (`cn_02_019`, adopted and effective 1990-10-30) states that the Regulations are enacted to determine the consular privileges and immunities of foreign consular posts and members in China and to facilitate the effective performance of their functions on behalf of their States in their consular districts.

Module `CnLaw.Semantics.Constitutional.ConsularPrivileges.Purpose`, namespace `CnLaw.Semantics.Constitutional.ConsularPrivileges.Purpose`. It does not duplicate existing `ConsularPrivileges` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 1 (purpose) | Determine consular privileges and immunities ∧ facilitate effective performance in consular district → Art. 1 purpose holds. | `art1_purpose_iff`, `art1_purpose_negated_iff`, `art1_purpose_edges` |

**Not included.** Specific findings on determination of privileges and effective performance are left to external facts or authoritative interpretation.

**Usage note.** Art. 1 is a conjunction of two purposes. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.Purpose`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/Purpose.lean --check-downstream` (5 candidates: 5 valid, 0 invalid; 5/5 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_019/articles/第001条.md`; national coverage registration is in [`data/semantic_coverage/consular-privileges-purpose.json`](../../../../data/semantic_coverage/consular-privileges-purpose.json).
