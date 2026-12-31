## Sports Law Art. 49: selection and formation of athletes and teams

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 49: athletes and teams representing the State and localities in major international and domestic sports events shall be selected and formed according to the principles of openness, fairness and selecting the best; measures for their selection and formation are prescribed by the State Council sports administrative department.

Module `CnLaw.Semantics.Administrative.Sports.AthleteSelection`, namespace `CnLaw.Semantics.Administrative.Sports.AthleteSelection`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 49(1) | Select and form athletes and teams by openness, fairness and merit principles → Article 49 satisfied. | `art49_athlete_selection_iff`, `art49_athlete_selection_negated_iff`, `art49_athlete_selection_edges` |
| Article 49(2) (supporting) | State Council sports department prescribes measures for athlete selection and team formation; article and paragraph pinned by theorem. | `art49_athlete_selection_iff`, `art49_supporting_provision` |

**Outside this module.** The assessment of openness, fairness and merit principles and the selection/formation measures — all determined by external norms or facts.

**Scope note.** Article 49 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.AthleteSelection`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AthleteSelection.lean --check-downstream` (8 candidates: 8 valid, 0 invalid; killed 8/8, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第049条.md`; national coverage entries are in [`data/semantic_coverage/sports-athlete-selection.json`](../../../../data/semantic_coverage/sports-athlete-selection.json).
