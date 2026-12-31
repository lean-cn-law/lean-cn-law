## Sports Law Art. 11: sports industry

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 11: the State supports the development of the sports industry, improves the sports industry system, regulates the order of the sports market, encourages the expansion of sports market supply, broadens financing channels for the sports industry, and promotes sports consumption.

Module `CnLaw.Semantics.Administrative.Sports.SportsIndustry`, namespace `CnLaw.Semantics.Administrative.Sports.SportsIndustry`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 11 (sports industry) | Support sports industry development ∧ improve industry system ∧ regulate market order ∧ encourage market supply ∧ broaden financing channels ∧ promote sports consumption → Article 11 satisfied. | `art11_sports_industry_iff`, `art11_sports_industry_negated_iff`, `art11_sports_industry_edges` |

**Outside this module.** The assessment of these measures — all determined by external norms or facts.

**Scope note.** Article 11 is a six-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SportsIndustry`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsIndustry.lean --check-downstream` (22 candidates: 22 valid, 0 invalid; killed 22/22, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第011条.md`; national coverage entries are in [`data/semantic_coverage/sports-industry.json`](../../../../data/semantic_coverage/sports-industry.json).
