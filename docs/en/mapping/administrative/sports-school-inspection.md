## Sports Law Art. 35: school sports inspection

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 35: education inspection agencies at all levels shall conduct inspection of school sports and publish inspection reports to the public.

Module `CnLaw.Semantics.Administrative.Sports.SchoolSportsInspection`, namespace `CnLaw.Semantics.Administrative.Sports.SchoolSportsInspection`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 35 (school sports inspection) | Education inspection agencies conduct inspection ∧ publish inspection report to the public → Article 35 satisfied. | `art35_school_sports_inspection_iff`, `art35_school_sports_inspection_negated_iff`, `art35_school_sports_inspection_edges` |

**Outside this module.** The assessment of inspection and report publication — all determined by external norms or facts.

**Scope note.** Article 35 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SchoolSportsInspection`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SchoolSportsInspection.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第035条.md`; national coverage entries are in [`data/semantic_coverage/sports-school-inspection.json`](../../../../data/semantic_coverage/sports-school-inspection.json).
