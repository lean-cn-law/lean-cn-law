## Foreign State Immunity Law Art. 22: application of conflicting provisions in international treaties

The Foreign State Immunity Law of the PRC (`cn_02_052`, adopted 2023-09-01, effective 2024-01-01), Article 22: where an international treaty concluded or participated in by the PRC differs from this Law, the provisions of that international treaty apply, except clauses on which the PRC has declared a reservation.

Module `CnLaw.Semantics.Constitutional.Immunity.TreatyConflictRules`, namespace `CnLaw.Semantics.Constitutional.Immunity.TreatyConflictRules`. Distinct from the existing `Immunity` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 22 (treaty conflict) | Treaty differs from Law ∧ apply treaty provisions ∧ not a PRC-declared reservation clause → Article 22 satisfied. | `art22_treaty_conflict_rules_iff`, `art22_treaty_conflict_rules_negated_iff`, `art22_treaty_conflict_rules_edges` |

**Outside this module.** The assessment of differing treaty provisions, application of treaty provisions and reservation exceptions — all determined by external norms or facts.

**Scope note.** Article 22 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.Immunity.TreatyConflictRules`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.Immunity.TreatyConflictRules.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_052/articles/第022条.md`; national coverage entries are in [`data/semantic_coverage/foreign-state-immunity-treaty-conflict.json`](../../../../data/semantic_coverage/foreign-state-immunity-treaty-conflict.json).
