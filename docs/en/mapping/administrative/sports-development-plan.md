## Sports Law Art. 3: including sports in the national economic and social development plan

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 3: people's governments at or above the county level shall include the sports cause in their national economic and social development plans.

Module `CnLaw.Semantics.Administrative.Sports.DevelopmentPlan`, namespace `CnLaw.Semantics.Administrative.Sports.DevelopmentPlan`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 3 (inclusion in development plan) | People's government at or above county level ∧ include sports cause in national economic and social development plan → Article 3 satisfied. | `art3_development_plan_iff`, `art3_development_plan_negated_iff`, `art3_development_plan_edges` |

**Outside this module.** The assessment of “people's government at or above county level” and “including sports in the national economic and social development plan” — all determined by external norms or facts.

**Scope note.** Article 3 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.DevelopmentPlan`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.DevelopmentPlan.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第003条.md`; national coverage entries are in [`data/semantic_coverage/sports-development-plan.json`](../../../../data/semantic_coverage/sports-development-plan.json).
