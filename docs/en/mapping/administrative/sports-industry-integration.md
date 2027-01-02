## Sports Law Art. 70: support, regulation and integrated development of the sports industry

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 70: the State supports and regulates the development of sports industries such as sports goods manufacturing and sports services, and promotes the integrated development of sports with health, culture, tourism, elderly care, science and technology.

Module `CnLaw.Semantics.Administrative.Sports.SportsIndustryIntegration`, namespace `CnLaw.Semantics.Administrative.Sports.SportsIndustryIntegration`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 70 (industry support and integration) | Support and regulate sports goods manufacturing and sports services industries ∧ promote integrated development with related sectors → Article 70 satisfied. | `art70_sports_industry_integration_iff`, `art70_sports_industry_integration_negated_iff`, `art70_sports_industry_integration_edges` |

**Outside this module.** The assessment of sports goods manufacturing and services industries and integrated sectors — all determined by external norms or facts; “etc.” is an open list.

**Scope note.** Article 70 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SportsIndustryIntegration`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsIndustryIntegration.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第070条.md`; national coverage entries are in [`data/semantic_coverage/sports-industry-integration.json`](../../../../data/semantic_coverage/sports-industry-integration.json).
