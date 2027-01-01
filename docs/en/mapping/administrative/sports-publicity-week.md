## Sports Law Art. 15: Sports Publicity Week

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 15: the week containing National Fitness Day on August 8 each year is Sports Publicity Week.

Module `CnLaw.Semantics.Administrative.Sports.SportsPublicityWeek`, namespace `CnLaw.Semantics.Administrative.Sports.SportsPublicityWeek`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 15 (Sports Publicity Week) | A week is the week containing National Fitness Day on August 8 each year → that week is Sports Publicity Week under Article 15; otherwise not satisfied. | `art15_sports_publicity_week_iff`, `art15_sports_publicity_week_negated_iff`, `art15_sports_publicity_week_edges` |

**Outside this module.** The assessment of whether a week contains National Fitness Day on August 8 is determined by external norms or facts.

**Scope note.** Article 15 is a designation provision. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SportsPublicityWeek`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsPublicityWeek.lean --check-downstream` (2 candidates: 2 valid, 0 invalid; killed 2/2, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第015条.md`; national coverage entries are in [`data/semantic_coverage/sports-publicity-week.json`](../../../../data/semantic_coverage/sports-publicity-week.json).
