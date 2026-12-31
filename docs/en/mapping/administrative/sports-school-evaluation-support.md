## Sports Law Art. 25: school sports evaluation and sports administrative department support

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 25: education administrative departments and schools shall incorporate sports into students' comprehensive quality evaluation, treat meeting the national student physique health standards as important content of education and teaching assessment, cultivate students' exercise habits, and enhance students' sports literacy; sports administrative departments shall provide guidance and help to schools in teaching sports knowledge and skills, organizing sports training, holding sports events, and managing sports venues and facilities, and cooperate with education administrative departments to promote the building of school teams and high-level teams.

Module `CnLaw.Semantics.Administrative.Sports.SchoolSportsEvaluationAndSupport`, namespace `CnLaw.Semantics.Administrative.Sports.SchoolSportsEvaluationAndSupport`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 25(1) | Include sports in comprehensive quality evaluation ∧ treat physique health standards as key assessment content ∧ cultivate exercise habits ∧ enhance sports literacy → Article 25 satisfied. | `art25_school_sports_evaluation_support_iff`, `art25_school_sports_evaluation_support_negated_iff`, `art25_school_sports_evaluation_support_edges` |
| Article 25(2) (supporting) | Sports administrative departments provide guidance and help to schools ∧ cooperate to promote school teams and high-level teams; article and paragraph pinned by theorem. | `art25_school_sports_evaluation_support_iff`, `art25_supporting_provision` |

**Outside this module.** The assessment of comprehensive quality evaluation, physique health standards, guidance/help and team building — all determined by external norms or facts; “etc.” is an open list.

**Scope note.** Article 25 is a six-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SchoolSportsEvaluationAndSupport`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SchoolSportsEvaluationAndSupport.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第025条.md`; national coverage entries are in [`data/semantic_coverage/sports-school-evaluation-support.json`](../../../../data/semantic_coverage/sports-school-evaluation-support.json).
