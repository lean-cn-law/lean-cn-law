## Sports Law Art. 10: youth and school sports

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 10: the State gives priority to developing youth and school sports, adheres to the integration of sports and education, coordinates cultural study with physical exercise, gives equal weight to physique and character, and promotes the all-round development of youth.

Module `CnLaw.Semantics.Administrative.Sports.YouthAndSchoolSports`, namespace `CnLaw.Semantics.Administrative.Sports.YouthAndSchoolSports`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 10 (youth and school sports) | Prioritize youth and school sports ∧ integrate sports and education ∧ coordinate cultural study and physical exercise ∧ equal weight to physique and character ∧ promote all-round youth development → Article 10 satisfied. | `art10_youth_school_sports_iff`, `art10_youth_school_sports_negated_iff`, `art10_youth_school_sports_edges` |

**Outside this module.** The assessment of the requirements and all-round youth development — all determined by external norms or facts.

**Scope note.** Article 10 is a five-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.YouthAndSchoolSports`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.YouthAndSchoolSports.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; killed 18/18, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第010条.md`; national coverage entries are in [`data/semantic_coverage/sports-youth-school-sports.json`](../../../../data/semantic_coverage/sports-youth-school-sports.json).
