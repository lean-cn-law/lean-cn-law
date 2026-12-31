## Sports Law Art. 19: social sports instructor system

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 19: the State implements the social sports instructor system; social sports instructors guide national fitness activities; the measures for the administration of social sports instructors are prescribed by the sports administrative department of the State Council.

Module `CnLaw.Semantics.Administrative.Sports.SocialSportsInstructors`, namespace `CnLaw.Semantics.Administrative.Sports.SocialSportsInstructors`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 19(1) | Implement social sports instructor system ∧ instructors guide fitness activities → Article 19 satisfied. | `art19_social_sports_instructors_iff`, `art19_social_sports_instructors_negated_iff`, `art19_social_sports_instructors_edges` |
| Article 19(2) (supporting) | State Council sports department prescribes administration measures; article and paragraph pinned by theorem. | `art19_social_sports_instructors_iff`, `art19_supporting_provision` |

**Outside this module.** The assessment of instructor qualifications, guiding activities and administration measures — all determined by external norms or facts.

**Scope note.** Article 19 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SocialSportsInstructors`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SocialSportsInstructors.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; killed 12/12, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第019条.md`; national coverage entries are in [`data/semantic_coverage/sports-social-instructors.json`](../../../../data/semantic_coverage/sports-social-instructors.json).
