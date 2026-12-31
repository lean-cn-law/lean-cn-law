## Sports Law Art. 29: academic level examination of the sports subject

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 29: the State incorporates the sports subject into the academic level examinations for junior and senior high schools and establishes an assessment mechanism suited to the characteristics of the subject; in assessing students with special physique such as the sick and disabled, their physical condition shall be fully considered.

Module `CnLaw.Semantics.Administrative.Sports.SportsSubjectExamination`, namespace `CnLaw.Semantics.Administrative.Sports.SportsSubjectExamination`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 29(1) | Include sports subject in junior/senior high academic level examinations ∧ establish assessment mechanism fitting subject characteristics → Article 29 satisfied. | `art29_sports_subject_examination_iff`, `art29_sports_subject_examination_negated_iff`, `art29_sports_subject_examination_edges` |
| Article 29(2) (supporting) | Fully consider physical condition of students with special physique such as sick or disabled; article and paragraph pinned by theorem. | `art29_sports_subject_examination_iff`, `art29_supporting_provision` |

**Outside this module.** The assessment of examination scope, assessment mechanism and consideration of physical conditions — all determined by external norms or facts.

**Scope note.** Article 29 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SportsSubjectExamination`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsSubjectExamination.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; killed 12/12, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第029条.md`; national coverage entries are in [`data/semantic_coverage/sports-subject-examination.json`](../../../../data/semantic_coverage/sports-subject-examination.json).
