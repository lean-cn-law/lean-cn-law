## Resident Identity Card Law Art. 1: legislative purpose

The Resident Identity Card Law of the PRC (`cn_04_042`, amended 2011-10-29, effective 2012-01-01), Article 1: this Law is enacted to prove the identity of citizens residing within the territory of the PRC, protect citizens' lawful rights and interests, facilitate citizens' social activities, and maintain social order.

Module `CnLaw.Semantics.Administrative.IdentityCard.Purpose`, namespace `CnLaw.Semantics.Administrative.IdentityCard.Purpose`. Distinct from the existing `IdentityCard` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 1 (legislative purpose) | Prove citizen identity ∧ protect lawful rights/interests ∧ facilitate social activities ∧ maintain social order → Article 1 purpose satisfied. | `art1_purpose_iff`, `art1_purpose_negated_iff`, `art1_purpose_edges` |

**Outside this module.** The assessment of the four purposes — all determined by external norms or facts.

**Scope note.** Article 1 is a four-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.IdentityCard.Purpose`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.IdentityCard.Purpose.lean --check-downstream` (13 candidates: 13 valid, 0 invalid; killed 13/13, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_042/articles/第001条.md`; national coverage entries are in [`data/semantic_coverage/identity-card-purpose.json`](../../../../data/semantic_coverage/identity-card-purpose.json).
