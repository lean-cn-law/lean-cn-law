## Sports Law Art. 31: physical education teachers and sports coaches

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 31: schools shall, in accordance with relevant state provisions, allocate sufficient qualified PE teachers and ensure that PE teachers enjoy equal treatment with teachers of other subjects; schools may establish sports coach positions; schools give priority to hiring qualified outstanding retired athletes for school sports teaching and training activities.

Module `CnLaw.Semantics.Administrative.Sports.PhysicalEducationTeachersAndCoaches`, namespace `CnLaw.Semantics.Administrative.Sports.PhysicalEducationTeachersAndCoaches`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 31(1) | Allocate enough qualified PE teachers ∧ equal treatment with other subject teachers → Article 31 satisfied. | `art31_pe_teachers_coaches_iff`, `art31_pe_teachers_coaches_negated_iff`, `art31_pe_teachers_coaches_edges` |
| Article 31(2),(3) (supporting) | Schools may establish sports coach positions ∧ give priority to qualified retired athletes; article and paragraph pinned by theorem. | `art31_pe_teachers_coaches_iff`, `art31_supporting_provisions` |

**Outside this module.** The assessment of qualified PE teachers, equal treatment, coach positions and retired athlete hiring — all determined by external norms or facts.

**Scope note.** Article 31 is a four-way conjunction; paragraph 2 is an enabling provision. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.PhysicalEducationTeachersAndCoaches`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.PhysicalEducationTeachersAndCoaches.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; killed 18/18, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第031条.md`; national coverage entries are in [`data/semantic_coverage/sports-pe-teachers-coaches.json`](../../../../data/semantic_coverage/sports-pe-teachers-coaches.json).
