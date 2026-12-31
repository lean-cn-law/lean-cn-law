## Sports Law Art. 112: misconduct liability and handling of sports-event gambling

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 112: where athletes, coaches or referees violate this Law and engage in conduct violating sports ethics and sports event rules, such as fraud or favoritism, sports organizations handle them according to relevant provisions; in serious circumstances with bad social impact, the county-level-or-above sports administrative department enters them into the list restricting or prohibiting participation in competitive sports activities; illegal gains are confiscated and a fine of 10,000 to 100,000 yuan is additionally imposed. Using sports events for gambling is investigated and handled by public security organs according to law.

Module `CnLaw.Semantics.Administrative.Sports.MisconductAndGamblingLiability`, namespace `CnLaw.Semantics.Administrative.Sports.MisconductAndGamblingLiability`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 112(1) (handling and list) | Athlete/coach/referee violates Law ∧ misconduct violating sports ethics/rules ∧ sports organization handles per provisions ∧ serious circumstances and bad social impact entered into restriction/prohibition list → Article 112(1) satisfied. | `art112_misconduct_liability_iff`, `art112_misconduct_liability_negated_iff`, `art112_misconduct_liability_edges` |
| Article 112(1) (illegal gains and fine) | Illegal gains are confiscated and a fine of 10,000–100,000 yuan is imposed; exact fen band 1,000,000–10,000,000 inclusive. | `art112_penalty_iff` |
| Article 112(2) (sports gambling) | Using sports events for gambling ∧ investigated by public security per law → Article 112(2) satisfied. | `art112_gambling_liability_iff`, `art112_gambling_liability_negated_iff`, `art112_gambling_liability_edges` |

**Outside this module.** The assessment of misconduct, serious circumstances, illegal gains and public security handling — all determined by external norms or facts.

**Scope note.** Article 112 is verified in two paragraphs: paragraph 1 is a four-way conjunction plus conditional confiscation/fine; paragraph 2 is a two-way conjunction. Both main models carry `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.MisconductAndGamblingLiability`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.MisconductAndGamblingLiability.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第112条.md`; national coverage entries are in [`data/semantic_coverage/sports-misconduct-and-gambling-liability.json`](../../../../data/semantic_coverage/sports-misconduct-and-gambling-liability.json).
