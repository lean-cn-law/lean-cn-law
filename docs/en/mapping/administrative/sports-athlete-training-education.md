## Sports Law Art. 42: athlete training, education and obligations

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 42: the State strengthens the cultivation and management of athletes and provides athletes with education in patriotism, collectivism, socialism, morality, discipline and rule of law; athletes shall actively participate in training and competitions, unite and cooperate, be willing to contribute, strive tenaciously, and continuously improve their competitive level.

Module `CnLaw.Semantics.Administrative.Sports.AthleteTrainingAndEducation`, namespace `CnLaw.Semantics.Administrative.Sports.AthleteTrainingAndEducation`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 42(1) | Strengthen training and management ∧ conduct patriotic, collective, socialist, moral, disciplinary and rule-of-law education → Article 42 satisfied. | `art42_athlete_training_education_iff`, `art42_athlete_training_education_negated_iff`, `art42_athlete_training_education_edges` |
| Article 42(2) (supporting) | Actively participate in training/competition ∧ unite and cooperate ∧ dare to contribute ∧ strive tenaciously ∧ continuously improve competitive level; article and paragraph pinned by theorem. | `art42_athlete_training_education_iff`, `art42_supporting_provision` |

**Outside this module.** The assessment of training/education content and athletes' obligations — all determined by external norms or facts.

**Scope note.** Article 42 is a seven-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.AthleteTrainingAndEducation`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AthleteTrainingAndEducation.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第042条.md`; national coverage entries are in [`data/semantic_coverage/sports-athlete-training-education.json`](../../../../data/semantic_coverage/sports-athlete-training-education.json).
