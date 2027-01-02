## Sports Law Art. 28: student (youth) games and school sports meetings

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 28: the State regularly holds national student (youth) games; local governments at all levels shall, in light of actual conditions, regularly organize regional student (youth) games; schools shall hold at least one school-wide sports meeting every academic year; public sports venues and facilities are encouraged to open free of charge to schools and provide service support; schools are encouraged to carry out various student sports exchange activities.

Module `CnLaw.Semantics.Administrative.Sports.StudentYouthGames`, namespace `CnLaw.Semantics.Administrative.Sports.StudentYouthGames`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 28(1) | State regularly holds national student games ∧ local governments organize regional games → Article 28 satisfied. | `art28_student_youth_games_iff`, `art28_student_youth_games_negated_iff`, `art28_student_youth_games_edges` |
| Article 28(2) (supporting) | Schools hold at least one school-wide sports meeting each academic year; article and paragraph pinned by theorem. | `art28_student_youth_games_iff`, `art28_supporting_provisions` |
| Article 28(3),(4) (supporting) | Public venues open free and provide service support ∧ schools carry out sports exchange activities; article and paragraph pinned by theorem. | `art28_student_youth_games_iff`, `art28_supporting_provisions` |

**Outside this module.** The assessment of “regularly”, “at least once per academic year” and “in light of actual conditions” — all determined by external norms or facts; paragraphs 3 and 4 are encouragement provisions.

**Scope note.** Article 28 is a five-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.StudentYouthGames`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.StudentYouthGames.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第028条.md`; national coverage entries are in [`data/semantic_coverage/sports-student-youth-games.json`](../../../../data/semantic_coverage/sports-student-youth-games.json).
