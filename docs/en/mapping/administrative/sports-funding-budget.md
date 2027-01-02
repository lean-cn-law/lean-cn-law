## Sports Law Art. 77: sports cause budget and investment mechanism

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 77: people's governments at or above county level shall include sports cause funds in their budgets and establish an investment mechanism adapted to national economic and social development.

Module `CnLaw.Semantics.Administrative.Sports.SportsFundingBudget`, namespace `CnLaw.Semantics.Administrative.Sports.SportsFundingBudget`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 77 (budget) | County-level-or-above governments include sports funds in their budget ∧ establish investment mechanism adapted to development → Article 77 satisfied. | `art77_sports_funding_budget_iff`, `art77_sports_funding_budget_negated_iff`, `art77_sports_funding_budget_edges` |

**Outside this module.** The assessment of budget inclusion and the investment mechanism — all determined by external norms or facts.

**Scope note.** Article 77 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SportsFundingBudget`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsFundingBudget.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第077条.md`; national coverage entries are in [`data/semantic_coverage/sports-funding-budget.json`](../../../../data/semantic_coverage/sports-funding-budget.json).
