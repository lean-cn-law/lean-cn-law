## Consular Privileges Regulations Art. 26: Principle of Reciprocity

Article 26 of the PRC Regulations on Consular Privileges and Immunities (`cn_02_019`, adopted and effective 1990-10-30) provides that where a foreign State grants consular privileges and immunities to China's posts, members and third-State consular officers different from those China grants to its counterparts, the Chinese Government may, on the principle of reciprocity, grant corresponding consular privileges and immunities.

Module `CnLaw.Semantics.Constitutional.ConsularPrivileges.Reciprocity`, namespace `CnLaw.Semantics.Constitutional.ConsularPrivileges.Reciprocity`. It does not duplicate existing `ConsularPrivileges` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 26 (reciprocity) | Foreign State grants different privileges ∧ Chinese Government grants corresponding privileges on reciprocity → Art. 26 holds. | `art26_reciprocity_iff`, `art26_reciprocity_negated_iff`, `art26_reciprocity_edges` |

**Not included.** Specific findings on comparison of privileges, reciprocity and corresponding grant are left to external facts or authoritative interpretation; "may grant" is discretionary and marked by input facts.

**Usage note.** Art. 26 is a conjunction of two requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.Reciprocity`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/Reciprocity.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_019/articles/第026条.md`; national coverage registration is in [`data/semantic_coverage/consular-privileges-reciprocity.json`](../../../../data/semantic_coverage/consular-privileges-reciprocity.json).
