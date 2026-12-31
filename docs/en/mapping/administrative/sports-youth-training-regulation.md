## Sports Law Art. 37: guidance and regulation of youth sports training services

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 37: the sports administrative department, together with relevant departments, guides and regulates enterprises, public institutions, social organizations and sports professionals in providing sports training and other services to youth.

Module `CnLaw.Semantics.Administrative.Sports.YouthSportsTrainingRegulation`, namespace `CnLaw.Semantics.Administrative.Sports.YouthSportsTrainingRegulation`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 37 (guidance and regulation of training) | Sports department with relevant departments guides and regulates ∧ providers offer youth sports training services → Article 37 satisfied. | `art37_youth_sports_training_regulation_iff`, `art37_youth_sports_training_regulation_negated_iff`, `art37_youth_sports_training_regulation_edges` |

**Outside this module.** The assessment of guidance/regulation and sports training services — all determined by external norms or facts; “etc.” is an open list.

**Scope note.** Article 37 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.YouthSportsTrainingRegulation`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.YouthSportsTrainingRegulation.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第037条.md`; national coverage entries are in [`data/semantic_coverage/sports-youth-training-regulation.json`](../../../../data/semantic_coverage/sports-youth-training-regulation.json).
