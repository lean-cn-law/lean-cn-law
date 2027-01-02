## Sports Law Art. 81: local coordinated planning and allocation of sports venues and facilities

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 81: county-level-or-above local people's governments shall, in accordance with relevant state provisions and based on the region's economic and social development level, population structure, environmental conditions and sports development needs, take overall planning into account, optimize the allocation of sports venues and facilities of all levels and types, and give priority to ensuring the construction and allocation of national fitness venues and facilities.

Module `CnLaw.Semantics.Administrative.Sports.LocalSportsFacilitiesPlanning`, namespace `CnLaw.Semantics.Administrative.Sports.LocalSportsFacilitiesPlanning`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 81 (venue planning and allocation) | County-level-or-above government per state rules ∧ based on socioeconomic, population, environment and sports needs ∧ overall balance ∧ optimize allocation ∧ prioritize national fitness venues → Article 81 satisfied. | `art81_local_sports_facilities_planning_iff`, `art81_local_sports_facilities_planning_negated_iff`, `art81_local_sports_facilities_planning_edges` |

**Outside this module.** The assessment of planning factors, coordinated optimization and priority guarantees — all determined by external norms or facts.

**Scope note.** Article 81 is a five-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.LocalSportsFacilitiesPlanning`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.LocalSportsFacilitiesPlanning.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; killed 18/18, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第081条.md`; national coverage entries are in [`data/semantic_coverage/sports-local-facilities-planning.json`](../../../../data/semantic_coverage/sports-local-facilities-planning.json).
