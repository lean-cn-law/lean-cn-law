## Sports Law Art. 46: preferential treatment for outstanding athletes in employment and further education

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 46: the State gives preferential treatment to outstanding athletes in employment and further education.

Module `CnLaw.Semantics.Administrative.Sports.OutstandingAthletePreferentialTreatment`, namespace `CnLaw.Semantics.Administrative.Sports.OutstandingAthletePreferentialTreatment`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 46 (preferential treatment) | Preferential treatment in employment ∧ preferential treatment in further education → Article 46 satisfied. | `art46_outstanding_athlete_treatment_iff`, `art46_outstanding_athlete_treatment_negated_iff`, `art46_outstanding_athlete_treatment_edges` |

**Outside this module.** The assessment of “outstanding athletes”, “employment and further education” and “preferential treatment” — all determined by external norms or facts.

**Scope note.** Article 46 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.OutstandingAthletePreferentialTreatment`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.OutstandingAthletePreferentialTreatment.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第046条.md`; national coverage entries are in [`data/semantic_coverage/sports-outstanding-athlete-treatment.json`](../../../../data/semantic_coverage/sports-outstanding-athlete-treatment.json).
