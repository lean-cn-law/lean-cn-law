## Family Education Promotion Law Art. 11: family education research and professional training

The Family Education Promotion Law of the PRC (`cn_06_028`, adopted 2021-10-23, effective 2022-01-01), Article 11: the State encourages family education research and higher education institutions to offer family education courses, supports normal universities and qualified higher education institutions in strengthening family education discipline construction, cultivates family education service professionals and conducts training for family education service personnel.

Module `CnLaw.Semantics.Social.FamilyEducation.FamilyEducationResearchAndTraining`, namespace `CnLaw.Semantics.Social.FamilyEducation.FamilyEducationResearchAndTraining`. Distinct from the existing `FamilyEducation` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 11 (research and training) | Encourages research ∧ encourages courses ∧ supports discipline construction ∧ cultivates professionals ∧ conducts personnel training → Article 11 satisfied. | `art11_family_education_research_training_iff`, `art11_family_education_research_training_negated_iff`, `art11_family_education_research_training_edges` |

**Outside this module.** The assessment of research encouragement, university courses, discipline construction, talent cultivation and personnel training — all determined by external norms or facts.

**Scope note.** Article 11 is a five-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Social.FamilyEducation.FamilyEducationResearchAndTraining`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Social.FamilyEducation.FamilyEducationResearchAndTraining.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; killed 18/18, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_06_028/articles/第011条.md`; national coverage entries are in [`data/semantic_coverage/family-education-research-training.json`](../../../../data/semantic_coverage/family-education-research-training.json).
