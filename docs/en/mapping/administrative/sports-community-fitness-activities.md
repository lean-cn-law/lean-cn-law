## Sports Law Art. 22: community organizations organizing national fitness activities

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 22: residents' committees, villagers' committees and other community organizations shall, in light of actual conditions, organize and carry out national fitness activities.

Module `CnLaw.Semantics.Administrative.Sports.CommunityFitnessActivities`, namespace `CnLaw.Semantics.Administrative.Sports.CommunityFitnessActivities`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 22 (community fitness activities) | Residents'/villagers' committee or other community organization ∧ in light of actual conditions ∧ organize national fitness activities → Article 22 satisfied. | `art22_community_fitness_activities_iff`, `art22_community_fitness_activities_negated_iff`, `art22_community_fitness_activities_edges` |

**Outside this module.** The assessment of community organization scope and actual conditions — all determined by external norms or facts.

**Scope note.** Article 22 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.CommunityFitnessActivities`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.CommunityFitnessActivities.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第022条.md`; national coverage entries are in [`data/semantic_coverage/sports-community-fitness-activities.json`](../../../../data/semantic_coverage/sports-community-fitness-activities.json).
