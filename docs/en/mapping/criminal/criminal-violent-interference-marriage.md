## Criminal Law Art. 257: violent interference with freedom of marriage

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 257: using violence to interfere with another person's freedom of marriage — up to two years or criminal detention. Where the offence of the preceding paragraph causes the death of the victim — two to seven years. An offence under the first paragraph is handled only upon complaint. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.ViolentInterferenceMarriageCrime` · namespace `CnLaw.Semantics.CriminalViolentInterferenceMarriage`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 257(1) (elements) | Uses violence ∧ interferes with another's freedom of marriage → elements established. | `art257_violent_interference_elements_iff`, `art257_violent_interference_elements_negated_iff`, `art257_violent_interference_elements_edges` |
| Article 257 two penalty tiers | Elements established and victim's death not caused → basic tier (up to two years or criminal detention); elements established and victim's death caused → aggravated result tier (two to seven years); the tiers are mutually exclusive. | `art257_penalty_tiers_iff`, `art257_penalty_tiers_negated_iff`, `art257_penalty_tiers_exclusive`, `art257_penalty_tiers_edges` |
| Article 257(1) basic-tier fixed-term bounds | Up to two years is 6 to 24 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art257_basic_fixed_term_bounds_iff`, `art257_basic_fixed_term_bounds_negated_iff`, `art257_basic_fixed_term_bounds_edges` |
| Article 257(2) aggravated-tier fixed-term bounds | Two to seven years is 24 to 84 months (Article 99 inclusive). | `art257_aggravated_fixed_term_bounds_iff`, `art257_aggravated_fixed_term_bounds_negated_iff`, `art257_aggravated_fixed_term_bounds_edges` |
| Article 257(3) (complaint-only) | Not the paragraph 2 result-aggravated case (i.e. a paragraph 1 offence) → complaint-only holds; a paragraph 2 offence → complaint-only does not apply. | `art257_complaint_required_iff`, `art257_complaint_required_negated_iff`, `art257_complaint_required_edges` |

**Outside this module.** The assessment of “uses violence”, “interferes with another's freedom of marriage” and “causes the death of the victim”; the subject and procedure of complaint (including Article 98); surrender, meritorious service, combined punishment; and sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 257(1) are “uses violence ∧ interferes with another's freedom of marriage”; the two penalty tiers are the basic tier and the result-aggravated tier for causing the victim's death (mutually exclusive); paragraph 3 conditions complaint-only on not being a paragraph 2 result-aggravated case; fixed-term months follow Articles 45 and 99 (6–24 / 24–84). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ViolentInterferenceMarriageCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ViolentInterferenceMarriageCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第257条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-violent-interference-marriage.json`](../../../../data/semantic_coverage/criminal-violent-interference-marriage.json).
