## Sports Law Art. 30: student physique health examination, monitoring and evaluation

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 30: schools shall establish a student physique health examination system; education, sports and health administrative departments shall strengthen monitoring and evaluation of student physique.

Module `CnLaw.Semantics.Administrative.Sports.StudentPhysiqueHealthMonitoring`, namespace `CnLaw.Semantics.Administrative.Sports.StudentPhysiqueHealthMonitoring`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 30 (physique health examination and monitoring) | Schools establish physique health examination system ∧ education, sports and health departments strengthen monitoring and evaluation → Article 30 satisfied. | `art30_student_physique_health_monitoring_iff`, `art30_student_physique_health_monitoring_negated_iff`, `art30_student_physique_health_monitoring_edges` |

**Outside this module.** The assessment of examination system content and monitoring/evaluation — all determined by external norms or facts.

**Scope note.** Article 30 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.StudentPhysiqueHealthMonitoring`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.StudentPhysiqueHealthMonitoring.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第030条.md`; national coverage entries are in [`data/semantic_coverage/sports-physique-health-monitoring.json`](../../../../data/semantic_coverage/sports-physique-health-monitoring.json).
