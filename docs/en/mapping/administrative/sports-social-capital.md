## Sports Law Art. 74: social capital investment in the sports industry

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 74: the State encourages social capital to invest in the sports industry, build sports facilities, develop sports products, and provide sports services.

Module `CnLaw.Semantics.Administrative.Sports.SocialCapitalInSports`, namespace `CnLaw.Semantics.Administrative.Sports.SocialCapitalInSports`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 74 (social capital) | State encourages social capital investment in sports industry ∧ build facilities ∧ develop products ∧ provide services → Article 74 satisfied. | `art74_social_capital_in_sports_iff`, `art74_social_capital_in_sports_negated_iff`, `art74_social_capital_in_sports_edges` |

**Outside this module.** The assessment of social capital investment, facility construction, product development and service provision — all determined by external norms or facts.

**Scope note.** Article 74 is a four-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SocialCapitalInSports`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SocialCapitalInSports.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; killed 14/14, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第074条.md`; national coverage entries are in [`data/semantic_coverage/sports-social-capital.json`](../../../../data/semantic_coverage/sports-social-capital.json).
