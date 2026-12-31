## Sports Law Art. 73: regional sports industry coordination and characteristic development

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 73: the State establishes a regional sports industry coordination and interaction mechanism, promotes interregional exchange and sharing of sports industry resources, and promotes coordinated regional sports development; the State supports localities in leveraging resource advantages to develop sports industries with regional and ethnic characteristics.

Module `CnLaw.Semantics.Administrative.Sports.RegionalSportsIndustry`, namespace `CnLaw.Semantics.Administrative.Sports.RegionalSportsIndustry`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 73(1) | Establish coordination/interaction mechanism ∧ promote resource exchange/sharing ∧ promote coordinated regional development → Article 73 satisfied. | `art73_regional_sports_industry_iff`, `art73_regional_sports_industry_negated_iff`, `art73_regional_sports_industry_edges` |
| Article 73(2) (supporting) | Support localities to leverage resource advantages ∧ develop regional/ethnic characteristic sports industries; article and paragraph pinned by theorem. | `art73_regional_sports_industry_iff`, `art73_supporting_provision` |

**Outside this module.** The assessment of coordination mechanisms, resource sharing, regional coordination and characteristic industries — all determined by external norms or facts.

**Scope note.** Article 73 is a five-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.RegionalSportsIndustry`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.RegionalSportsIndustry.lean --check-downstream` (20 candidates: 20 valid, 0 invalid; killed 20/20, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第073条.md`; national coverage entries are in [`data/semantic_coverage/sports-regional-industry.json`](../../../../data/semantic_coverage/sports-regional-industry.json).
