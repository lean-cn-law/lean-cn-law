## Foreign State Immunity Law Art. 2: definition of foreign state

The Foreign State Immunity Law of the PRC (`cn_02_052`, adopted 2023-09-01, effective 2024-01-01), Article 2: “foreign state” under this Law includes: (1) a foreign sovereign state; (2) a state organ or component of a foreign sovereign state; (3) an organization or individual authorized by a foreign sovereign state to exercise sovereign power and acting on the basis of that authorization.

Module `CnLaw.Semantics.Constitutional.Immunity.ForeignStateDefinition`, namespace `CnLaw.Semantics.Constitutional.Immunity.ForeignStateDefinition`. Distinct from the existing `Immunity` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 2 (definition) | Foreign sovereign state ∨ its organ/component ∨ its authorized org/individual exercising sovereign power → falls within “foreign state” | `art2_foreign_state_definition_iff`, `art2_foreign_state_definition_negated_iff`, `art2_foreign_state_definition_edges` |

**Outside this module.** The assessment of the three categories — all determined by external norms or facts.

**Scope note.** Article 2 is a three-way disjunctive definition. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.Immunity.ForeignStateDefinition`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.Immunity.ForeignStateDefinition.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_052/articles/第002条.md`; national coverage entries are in [`data/semantic_coverage/foreign-state-immunity-definition.json`](../../../../data/semantic_coverage/foreign-state-immunity-definition.json).
