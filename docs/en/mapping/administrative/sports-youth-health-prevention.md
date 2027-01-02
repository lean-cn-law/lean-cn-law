## Sports Law Art. 36: youth sports activities and health prevention

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 36: education and sports administrative departments and schools shall organize and guide youth to participate in sports activities, prevent and control adverse health conditions such as myopia and obesity among youth, and families shall cooperate.

Module `CnLaw.Semantics.Administrative.Sports.YouthHealthPrevention`, namespace `CnLaw.Semantics.Administrative.Sports.YouthHealthPrevention`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 36 (youth health prevention) | Departments and schools organize/guide youth sports ∧ prevent/control myopia, obesity and other adverse conditions ∧ families cooperate → Article 36 satisfied. | `art36_youth_health_prevention_iff`, `art36_youth_health_prevention_negated_iff`, `art36_youth_health_prevention_edges` |

**Outside this module.** The assessment of organizing/guiding, health prevention and family cooperation — all determined by external norms or facts; “etc.” is an open list.

**Scope note.** Article 36 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.YouthHealthPrevention`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.YouthHealthPrevention.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第036条.md`; national coverage entries are in [`data/semantic_coverage/sports-youth-health-prevention.json`](../../../../data/semantic_coverage/sports-youth-health-prevention.json).
