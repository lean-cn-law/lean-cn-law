## Sports Law Art. 117: handling of athletes' anti-doping violations

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 117: where an athlete violates anti-doping rules, relevant sports social organizations, athlete management units or sports event organizers impose handling measures such as disqualification, cancellation of competition results or suspension.

Module `CnLaw.Semantics.Administrative.Sports.AthleteDopingSanction`, namespace `CnLaw.Semantics.Administrative.Sports.AthleteDopingSanction`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 117 (athlete sanction) | Athlete violates anti-doping rules ∧ handled by social org, management unit or event organizer ∧ measures include disqualification, cancellation or suspension → Article 117 satisfied. | `art117_athlete_doping_sanction_iff`, `art117_athlete_doping_sanction_negated_iff`, `art117_athlete_doping_sanction_edges` |

**Outside this module.** The assessment of anti-doping violations and handling measures — all determined by external norms or facts; “etc.” is an open list.

**Scope note.** Article 117 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.AthleteDopingSanction`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AthleteDopingSanction.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第117条.md`; national coverage entries are in [`data/semantic_coverage/sports-athlete-doping-sanction.json`](../../../../data/semantic_coverage/sports-athlete-doping-sanction.json).
