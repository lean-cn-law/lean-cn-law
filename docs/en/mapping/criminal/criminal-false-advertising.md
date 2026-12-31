## Criminal Law Art. 222: false advertising

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 222: advertisers, advertising operators or advertising publishers, in violation of State regulations, using advertisements to make false promotions of goods or services, in serious circumstances: up to two years or criminal detention, and/or a fine. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.FalseAdvertisingCrime` · namespace `CnLaw.Semantics.CriminalFalseAdvertising`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 222 (elements) | Advertiser violates State regulations ∧ false promotion of goods or services by advertisement ∧ serious circumstances → elements established. | `art222_elements_iff`, `art222_elements_negated_iff`, `art222_elements_edges` |
| Article 222 fixed-term bounds | Up to two years is 6 to 24 months (Article 45 six-month floor; Article 99 inclusive); criminal detention and fine not modeled here. | `art222_fixed_term_bounds_iff`, `art222_fixed_term_bounds_negated_iff`, `art222_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “advertiser, advertising operator, advertising publisher”, “violation of State regulations”, “false promotion of goods or services by advertisement” and “serious circumstances”; criminal detention and fine; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 222 are a three-way conjunction; fixed-term months follow Articles 45 and 99 (6–24). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FalseAdvertisingCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FalseAdvertisingCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第222条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-false-advertising.json`](../../../../data/semantic_coverage/criminal-false-advertising.json).
