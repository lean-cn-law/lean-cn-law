## Criminal Law Art. 203: evading recovery of tax arrears

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 203: a taxpayer who, having failed to pay the tax payable, adopts the means of transferring or concealing property, causing the tax authority to be unable to recover the tax arrears, where the amount is 10,000 yuan or more but less than 100,000 yuan: up to three years or criminal detention, and/or a fine of 1 to 5 times the tax arrears; where the amount is 100,000 yuan or more: three to seven years and a fine of 1 to 5 times the tax arrears. Articles 45 and 99 support the month and multiple bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.TaxArrearsEvasionCrime` · namespace `CnLaw.Semantics.CriminalTaxArrearsEvasion`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 203 (elements) | Owes tax ∧ transfers or conceals property ∧ causes tax authority unable to recover → elements established. | `art203_elements_iff`, `art203_elements_negated_iff`, `art203_elements_edges` |
| Article 203 basic amount tier | 10,000 ≤ amount < 100,000 yuan. | `art203_basic_amount_tier_iff`, `art203_basic_amount_tier_negated_iff`, `art203_basic_amount_tier_edges` |
| Article 203 aggravated amount tier | 100,000 ≤ amount yuan; exclusive with basic tier (`art203_amount_tiers_exclusive`). | `art203_aggravated_amount_tier_iff`, `art203_aggravated_amount_tier_negated_iff`, `art203_aggravated_amount_tier_edges` |
| Article 203 basic fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art203_basic_fixed_term_bounds_iff`, `art203_basic_fixed_term_bounds_negated_iff`, `art203_basic_fixed_term_bounds_edges` |
| Article 203 aggravated fixed-term bounds | Three to seven years is 36 to 84 months (Article 99 inclusive). | `art203_aggravated_fixed_term_bounds_iff`, `art203_aggravated_fixed_term_bounds_negated_iff`, `art203_aggravated_fixed_term_bounds_edges` |
| Article 203 fine multiple bounds | Tax arrears ≤ fine ∧ fine ≤ 5 × tax arrears (1 to 5 times, inclusive, in fen). | `art203_fine_ratio_bounds_iff`, `art203_fine_ratio_bounds_negated_iff`, `art203_fine_ratio_bounds_edges` |

**Outside this module.** The assessment of “transferring or concealing property”, “causing the tax authority unable to recover” and “amount”; criminal detention; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 203 are a three-way conjunction; the amount tiers (10,000 ≤ amount < 100,000 vs ≥ 100,000) are exclusive; fixed-term months follow Articles 45 and 99 (6–36, 36–84); the fine band is the closed 1–5 times interval of the tax arrears. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TaxArrearsEvasionCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TaxArrearsEvasionCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第203条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-tax-arrears-evasion.json`](../../../../data/semantic_coverage/criminal-tax-arrears-evasion.json).
