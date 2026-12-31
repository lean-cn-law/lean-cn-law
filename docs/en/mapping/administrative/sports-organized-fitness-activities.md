## Sports Law Art. 21: state organs, enterprises and mass organizations organizing national fitness activities

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 21: state organs, enterprises, public institutions, trade unions, Communist Youth League, women's federations, disabled persons' federations and other mass organizations shall, according to their respective characteristics, organize and carry out daily physical exercise, sports meets at all levels and other national fitness activities.

Module `CnLaw.Semantics.Administrative.Sports.OrganizedFitnessActivities`, namespace `CnLaw.Semantics.Administrative.Sports.OrganizedFitnessActivities`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 21 (units and mass organizations) | Designated unit or mass organization ∧ according to own characteristics ∧ organize daily exercise, sports meets and other fitness activities → Article 21 satisfied. | `art21_organized_fitness_activities_iff`, `art21_organized_fitness_activities_negated_iff`, `art21_organized_fitness_activities_edges` |

**Outside this module.** The assessment of the subject scope, characteristics and activity forms — all determined by external norms or facts; “etc.” is an open list.

**Scope note.** Article 21 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.OrganizedFitnessActivities`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.OrganizedFitnessActivities.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第021条.md`; national coverage entries are in [`data/semantic_coverage/sports-organized-fitness-activities.json`](../../../../data/semantic_coverage/sports-organized-fitness-activities.json).
