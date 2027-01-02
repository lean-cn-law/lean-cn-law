## Sports Law Art. 71: upgrading sports goods manufacturing, cultivating sports services and industry incentives

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 71: the State supports the innovative development of sports goods manufacturing, encourages enterprises to increase R&D investment and adopt new technologies, processes and materials, and promotes the transformation and upgrading of sports goods manufacturing; the State cultivates service sectors such as fitness and leisure, competition performance, venue services, sports brokerage and sports training, and improves the level and quality of the sports service industry; qualified sports industries enjoy preferential fiscal, tax and land policies according to law.

Module `CnLaw.Semantics.Administrative.Sports.SportsIndustryUpgrading`, namespace `CnLaw.Semantics.Administrative.Sports.SportsIndustryUpgrading`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 71(1) | Support manufacturing innovation ∧ encourage R&D and new tech/process/materials ∧ promote transformation and upgrading → Article 71 satisfied. | `art71_sports_industry_upgrading_iff`, `art71_sports_industry_upgrading_negated_iff`, `art71_sports_industry_upgrading_edges` |
| Article 71(2),(3) (supporting) | Cultivate service sectors ∧ improve service level/quality ∧ qualified industries enjoy incentives; article and paragraph pinned by theorem. | `art71_sports_industry_upgrading_iff`, `art71_supporting_provisions` |

**Outside this module.** The assessment of innovation, R&D, transformation/upgrading, service sectors, quality and incentives — all determined by external norms or facts; “etc.” is an open list.

**Scope note.** Article 71 is a six-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SportsIndustryUpgrading`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsIndustryUpgrading.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第071条.md`; national coverage entries are in [`data/semantic_coverage/sports-industry-upgrading.json`](../../../../data/semantic_coverage/sports-industry-upgrading.json).
