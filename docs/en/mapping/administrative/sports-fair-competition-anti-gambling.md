## Sports Law Art. 51: fair competition, sports ethics and prohibition of gambling

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 51: sports events follow the principle of fair competition; organizers of sports events and athletes, coaches and referees shall abide by sports ethics and sports event rules and shall not engage in fraud, favoritism or malpractice; any organization or individual is strictly prohibited from using sports events to gamble.

Module `CnLaw.Semantics.Administrative.Sports.FairCompetitionAndAntiGambling`, namespace `CnLaw.Semantics.Administrative.Sports.FairCompetitionAndAntiGambling`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 51(1) | Sports events follow fair competition principle → Article 51 satisfied. | `art51_fair_competition_anti_gambling_iff`, `art51_fair_competition_anti_gambling_negated_iff`, `art51_fair_competition_anti_gambling_edges` |
| Article 51(2),(3) (supporting) | Organizers and athletes/coaches/referees abide by ethics/rules, no fraud/malpractice ∧ strictly prohibit gambling via sports events; article and paragraph pinned by theorem. | `art51_fair_competition_anti_gambling_iff`, `art51_supporting_provisions` |

**Outside this module.** The assessment of fair competition, sports ethics and event rules, fraud and gambling — all determined by external norms or facts.

**Scope note.** Article 51 is a four-way conjunction; “shall not” and “strictly prohibited” are modelled as facts of non-occurrence/absence. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.FairCompetitionAndAntiGambling`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.FairCompetitionAndAntiGambling.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; killed 18/18, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第051条.md`; national coverage entries are in [`data/semantic_coverage/sports-fair-competition-anti-gambling.json`](../../../../data/semantic_coverage/sports-fair-competition-anti-gambling.json).
