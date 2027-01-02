## Sports Law Art. 23: care and safeguards for special groups' participation in national fitness activities

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 23: the whole society shall care about and support the participation of minors, women, the elderly and persons with disabilities in national fitness activities; people's governments at all levels shall take measures to provide convenience and safeguards for their safe participation.

Module `CnLaw.Semantics.Administrative.Sports.SpecialGroupsFitnessSupport`, namespace `CnLaw.Semantics.Administrative.Sports.SpecialGroupsFitnessSupport`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 23 (special group safeguards) | Society cares for and supports participation ∧ governments at all levels take measures ∧ provide convenience and safeguards for safe participation → Article 23 satisfied. | `art23_special_groups_fitness_support_iff`, `art23_special_groups_fitness_support_negated_iff`, `art23_special_groups_fitness_support_edges` |

**Outside this module.** The assessment of care, support, measures, convenience and safeguards — all determined by external norms or facts.

**Scope note.** Article 23 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SpecialGroupsFitnessSupport`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SpecialGroupsFitnessSupport.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第023条.md`; national coverage entries are in [`data/semantic_coverage/sports-special-groups-fitness-support.json`](../../../../data/semantic_coverage/sports-special-groups-fitness-support.json).
