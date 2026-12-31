## Sports Law Art. 91: sports arbitration system

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 91: the State establishes a sports arbitration system to resolve sports disputes promptly and fairly and protect parties' lawful rights and interests; sports arbitration is conducted independently according to law and is free from interference by administrative organs, social organizations and individuals.

Module `CnLaw.Semantics.Administrative.Sports.SportsArbitration`, namespace `CnLaw.Semantics.Administrative.Sports.SportsArbitration`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 91(1) | Establish arbitration system ∧ resolve disputes promptly and fairly ∧ protect parties' lawful rights/interests → Article 91 satisfied. | `art91_sports_arbitration_iff`, `art91_sports_arbitration_negated_iff`, `art91_sports_arbitration_edges` |
| Article 91(2) (supporting) | Arbitration conducted independently per law ∧ free from interference by administrative organs, social organizations and individuals; article and paragraph pinned by theorem. | `art91_sports_arbitration_iff`, `art91_supporting_provision` |

**Outside this module.** The assessment of the arbitration system, dispute resolution, rights protection and independence — all determined by external norms or facts.

**Scope note.** Article 91 is a five-way conjunction; “free from interference” is modelled as absence of interference. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SportsArbitration`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsArbitration.lean --check-downstream` (20 candidates: 20 valid, 0 invalid; killed 20/20, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第091条.md`; national coverage entries are in [`data/semantic_coverage/sports-arbitration.json`](../../../../data/semantic_coverage/sports-arbitration.json).
