## Sports Law Art. 88: maintenance and management mechanism for national fitness public venues and facilities

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 88: county-level-or-above local people's governments shall establish a maintenance and management mechanism for national fitness public venues and facilities, and clarify management and maintenance responsibilities.

Module `CnLaw.Semantics.Administrative.Sports.FitnessVenueMaintenance`, namespace `CnLaw.Semantics.Administrative.Sports.FitnessVenueMaintenance`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 88 (maintenance management mechanism) | County-level-or-above government establishes maintenance management mechanism ∧ clarifies management and maintenance responsibilities → Article 88 satisfied. | `art88_fitness_venue_maintenance_iff`, `art88_fitness_venue_maintenance_negated_iff`, `art88_fitness_venue_maintenance_edges` |

**Outside this module.** The assessment of maintenance management mechanisms and allocation of responsibilities — all determined by external norms or facts.

**Scope note.** Article 88 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.FitnessVenueMaintenance`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.FitnessVenueMaintenance.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第088条.md`; national coverage entries are in [`data/semantic_coverage/sports-fitness-venue-maintenance.json`](../../../../data/semantic_coverage/sports-fitness-venue-maintenance.json).
