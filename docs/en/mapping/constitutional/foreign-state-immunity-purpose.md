## Foreign State Immunity Law Art. 1: legislative purpose

The Foreign State Immunity Law of the PRC (`cn_02_052`, adopted 2023-09-01, effective 2024-01-01), Article 1: this Law is enacted in accordance with the Constitution to improve the foreign state immunity system, clarify the jurisdiction of PRC courts over civil cases involving foreign states and their property, protect parties' lawful rights and interests, uphold the sovereign equality of States, and promote friendly foreign exchanges.

Module `CnLaw.Semantics.Constitutional.Immunity.Purpose`, namespace `CnLaw.Semantics.Constitutional.Immunity.Purpose`. Distinct from the existing `Immunity` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 1 (legislative purpose) | Improve immunity system ∧ clarify jurisdiction ∧ protect parties' rights ∧ uphold sovereign equality ∧ promote friendly exchanges ∧ per Constitution → Article 1 purpose satisfied. | `art1_purpose_iff`, `art1_purpose_negated_iff`, `art1_purpose_edges` |

**Outside this module.** The assessment of the six purposes — all determined by external norms or facts.

**Scope note.** Article 1 is a six-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.Immunity.Purpose`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.Immunity.Purpose.lean --check-downstream` (21 candidates: 21 valid, 0 invalid; killed 21/21, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_052/articles/第001条.md`; national coverage entries are in [`data/semantic_coverage/foreign-state-immunity-purpose.json`](../../../../data/semantic_coverage/foreign-state-immunity-purpose.json).
