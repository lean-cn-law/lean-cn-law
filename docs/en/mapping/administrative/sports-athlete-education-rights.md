## Sports Law Art. 44: athletes' cultural education rights and compulsory education safeguards

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 44: the State guarantees athletes' right to receive cultural education according to law; sports and education administrative departments shall ensure that athletes of compulsory education age complete compulsory education.

Module `CnLaw.Semantics.Administrative.Sports.AthleteEducationRights`, namespace `CnLaw.Semantics.Administrative.Sports.AthleteEducationRights`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 44(1) | State guarantees athletes' right to receive cultural education → Article 44 satisfied. | `art44_athlete_education_rights_iff`, `art44_athlete_education_rights_negated_iff`, `art44_athlete_education_rights_edges` |
| Article 44(2) (supporting) | Sports and education departments ensure compulsory education for athletes of compulsory education age; article and paragraph pinned by theorem. | `art44_athlete_education_rights_iff`, `art44_supporting_provision` |

**Outside this module.** The assessment of cultural education rights and compulsory education safeguards — all determined by external norms or facts.

**Scope note.** Article 44 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.AthleteEducationRights`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AthleteEducationRights.lean --check-downstream` (8 candidates: 8 valid, 0 invalid; killed 8/8, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第044条.md`; national coverage entries are in [`data/semantic_coverage/sports-athlete-education-rights.json`](../../../../data/semantic_coverage/sports-athlete-education-rights.json).
