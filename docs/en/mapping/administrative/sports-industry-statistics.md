## Sports Law Art. 76: sports industry statistics

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 76: the State improves the sports industry statistical system, carries out sports industry statistical monitoring, and regularly publishes sports industry data.

Module `CnLaw.Semantics.Administrative.Sports.SportsIndustryStatistics`, namespace `CnLaw.Semantics.Administrative.Sports.SportsIndustryStatistics`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 76 (industry statistics) | Improve statistical system ∧ carry out statistical monitoring ∧ regularly publish data → Article 76 satisfied. | `art76_sports_industry_statistics_iff`, `art76_sports_industry_statistics_negated_iff`, `art76_sports_industry_statistics_edges` |

**Outside this module.** The assessment of the statistical system, statistical monitoring and regular publication — all determined by external norms or facts.

**Scope note.** Article 76 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SportsIndustryStatistics`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsIndustryStatistics.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第076条.md`; national coverage entries are in [`data/semantic_coverage/sports-industry-statistics.json`](../../../../data/semantic_coverage/sports-industry-statistics.json).
