## Sports Law Art. 50: graded and classified management of sports events

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 50: the State implements graded and classified management of sports events and activities, with specific measures prescribed by the State Council sports administrative department.

Module `CnLaw.Semantics.Administrative.Sports.SportsEventGradedManagement`, namespace `CnLaw.Semantics.Administrative.Sports.SportsEventGradedManagement`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 50 (graded and classified management) | State implements graded and classified management of sports events ∧ State Council sports department prescribes measures → Article 50 satisfied. | `art50_sports_event_graded_management_iff`, `art50_sports_event_graded_management_negated_iff`, `art50_sports_event_graded_management_edges` |

**Outside this module.** The content of grading/classification and specific measures — all determined by external norms or facts.

**Scope note.** Article 50 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SportsEventGradedManagement`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsEventGradedManagement.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第050条.md`; national coverage entries are in [`data/semantic_coverage/sports-event-graded-management.json`](../../../../data/semantic_coverage/sports-event-graded-management.json).
