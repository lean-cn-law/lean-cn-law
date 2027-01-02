## Sports Law Art. 103: sports market supervision and management

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 103: market regulation, sports administration and other departments of people's governments at or above county level supervise and manage the sports market in accordance with their respective duties.

Module `CnLaw.Semantics.Administrative.Sports.SportsMarketSupervision`, namespace `CnLaw.Semantics.Administrative.Sports.SportsMarketSupervision`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 103 (market supervision) | County-level-or-above market regulation and sports administration departments ∧ supervise/manage sports market within respective duties → Article 103 satisfied. | `art103_sports_market_supervision_iff`, `art103_sports_market_supervision_negated_iff`, `art103_sports_market_supervision_edges` |

**Outside this module.** The assessment of departmental scope and respective duties — all determined by external norms or facts.

**Scope note.** Article 103 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SportsMarketSupervision`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsMarketSupervision.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第103条.md`; national coverage entries are in [`data/semantic_coverage/sports-market-supervision.json`](../../../../data/semantic_coverage/sports-market-supervision.json).
