## Sports Law Art. 18: national fitness plan and coordination mechanism

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 18: the State implements the national fitness plan, formulates and implements physical exercise standards, regularly conducts citizen physique monitoring and national fitness activity surveys, and carries out scientific fitness guidance; the State establishes a national fitness coordination mechanism; people's governments at or above county level shall regularly organize relevant departments to evaluate the implementation of the national fitness plan and make the evaluation public.

Module `CnLaw.Semantics.Administrative.Sports.NationalFitnessPlan`, namespace `CnLaw.Semantics.Administrative.Sports.NationalFitnessPlan`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 18(1) | Implement national fitness plan ∧ formulate/implement exercise standards ∧ regularly conduct physique monitoring and fitness survey ∧ carry out scientific fitness guidance → Article 18 satisfied. | `art18_national_fitness_plan_iff`, `art18_national_fitness_plan_negated_iff`, `art18_national_fitness_plan_edges` |
| Article 18(2) (supporting) | Establish national fitness coordination mechanism; article and paragraph pinned by theorem. | `art18_national_fitness_plan_iff`, `art18_supporting_provisions` |
| Article 18(3) (supporting) | County-level-or-above governments regularly organize evaluation ∧ disclose evaluation to the public; article and paragraph pinned by theorem. | `art18_national_fitness_plan_iff`, `art18_supporting_provisions` |

**Outside this module.** The assessment of exercise standards, physique monitoring, evaluation and disclosure — all determined by external norms or facts.

**Scope note.** Article 18 is a seven-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.NationalFitnessPlan`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.NationalFitnessPlan.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第018条.md`; national coverage entries are in [`data/semantic_coverage/sports-national-fitness-plan.json`](../../../../data/semantic_coverage/sports-national-fitness-plan.json).
