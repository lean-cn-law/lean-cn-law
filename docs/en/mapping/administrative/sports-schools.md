## Sports Law Art. 38: sports schools

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 38: sports schools at all levels and of all types shall implement compulsory education for school-age students according to law and, in accordance with the teaching and training syllabus formulated by the State Council sports administrative department, carry out amateur sports training; education administrative departments shall incorporate the cultural education of sports schools into their management scope; people's governments at all levels shall support sports schools in venues, facilities, funding and personnel.

Module `CnLaw.Semantics.Administrative.Sports.SportsSchools`, namespace `CnLaw.Semantics.Administrative.Sports.SportsSchools`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 38(1) | Sports schools implement compulsory education for school-age students ∧ carry out amateur training per syllabus → Article 38 satisfied. | `art38_sports_schools_iff`, `art38_sports_schools_negated_iff`, `art38_sports_schools_edges` |
| Article 38(2),(3) (supporting) | Education departments include cultural education in management ∧ governments support in venues, facilities, funding and personnel; article and paragraph pinned by theorem. | `art38_sports_schools_iff`, `art38_supporting_provisions` |

**Outside this module.** The assessment of compulsory education implementation, teaching/training syllabus, cultural education management and government support — all determined by external norms or facts; “etc.” is an open list.

**Scope note.** Article 38 is a four-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SportsSchools`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsSchools.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; killed 18/18, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第038条.md`; national coverage entries are in [`data/semantic_coverage/sports-schools.json`](../../../../data/semantic_coverage/sports-schools.json).
