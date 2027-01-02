## Criminal Law Art. 380: refusing or intentionally delaying military orders in wartime

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 380: in wartime refusing or intentionally delaying military orders, if the circumstances are serious: a fine on the unit, and for the directly responsible persons in charge and other directly responsible persons, up to five years or criminal detention; causing serious consequences: five years or more. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.WartimeMilitaryOrderCrime` · namespace `CnLaw.Semantics.CriminalWartimeMilitaryOrder`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 380 (elements) | (Refuses military orders in wartime ∨ intentionally delays military orders in wartime) ∧ serious circumstances → elements established. | `art380_elements_iff`, `art380_elements_negated_iff`, `art380_elements_edges` |
| Article 380 (two penalty tiers) | Elements established ∧ no serious consequences → basic tier (up to five years or criminal detention); elements established ∧ serious consequences → aggravated tier (five years or more); the tiers are exclusive. | `art380_penalty_tiers_iff`, `art380_penalty_tiers_negated_iff`, `art380_penalty_tiers_exclusive`, `art380_penalty_tiers_edges` |
| Article 380 basic fixed-term bounds | Up to five years is 6 to 60 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art380_basic_fixed_term_bounds_iff`, `art380_basic_fixed_term_bounds_negated_iff`, `art380_basic_fixed_term_bounds_edges` |
| Article 380 aggravated fixed-term bounds | Five years or more, capped at fifteen years by Article 45, is 60 to 180 months (Article 99 inclusive). | `art380_aggravated_fixed_term_bounds_iff`, `art380_aggravated_fixed_term_bounds_negated_iff`, `art380_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “wartime”, “military orders”, “refuses”, “intentionally delays”, “serious circumstances”, “serious consequences”, “unit” and “directly responsible persons in charge and other directly responsible persons”, and the amount of fines; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention — all determined by external norms or facts.

**Scope note.** The elements of Article 380 are “(refuses military orders in wartime ∨ intentionally delays military orders in wartime) ∧ serious circumstances”; the penalty has a basic and a serious-consequences tier (mutually exclusive); the article imposes a fine on the unit and punishes the directly responsible persons; fixed-term months follow Articles 45 and 99 (6–60, 60–180). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.WartimeMilitaryOrderCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/WartimeMilitaryOrderCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第380条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-wartime-military-order.json`](../../../../data/semantic_coverage/criminal-wartime-military-order.json).
