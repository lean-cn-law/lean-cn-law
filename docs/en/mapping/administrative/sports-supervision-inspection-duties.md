## Sports Law Art. 101: sports supervision and inspection duties

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 101: sports administrative departments of people's governments at or above county level and relevant departments shall actively perform supervision and inspection duties and timely handle discovered violations of this Law; for matters not within their own jurisdiction, they shall timely notify in writing and transfer them to relevant departments for investigation and handling.

Module `CnLaw.Semantics.Administrative.Sports.SupervisionInspectionDuties`, namespace `CnLaw.Semantics.Administrative.Sports.SupervisionInspectionDuties`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 101 (supervision and inspection duties) | Actively perform supervision/inspection duties ∧ timely handle violations ∧ timely written notification and transfer of non-jurisdiction matters → Article 101 satisfied. | `art101_supervision_inspection_duties_iff`, `art101_supervision_inspection_duties_negated_iff`, `art101_supervision_inspection_duties_edges` |

**Outside this module.** The assessment of supervision/inspection, handling and transfer — all determined by external norms or facts.

**Scope note.** Article 101 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SupervisionInspectionDuties`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SupervisionInspectionDuties.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第101条.md`; national coverage entries are in [`data/semantic_coverage/sports-supervision-inspection-duties.json`](../../../../data/semantic_coverage/sports-supervision-inspection-duties.json).
