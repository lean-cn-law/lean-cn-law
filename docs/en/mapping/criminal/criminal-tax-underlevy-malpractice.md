## Criminal Law Art. 404: malpractice in failing to levy or under-levying tax

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 404: tax authority personnel who engage in favouritism and malpractice by failing to levy or levying less than the tax due, causing major losses to state tax revenue: up to five years or criminal detention; causing especially major losses: five years or more. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.TaxUnderlevyMalpracticeCrime` · namespace `CnLaw.Semantics.CriminalTaxUnderlevyMalpractice`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 404 (elements) | Tax authority personnel engage in favouritism and malpractice ∧ (fail to levy ∨ levy less than the tax due) ∧ cause major losses to state tax revenue → elements established. | `art404_elements_iff`, `art404_elements_negated_iff`, `art404_elements_edges` |
| Article 404 (two penalty tiers) | Elements established ∧ no especially major losses → basic tier (up to five years or criminal detention); elements established ∧ especially major losses → aggravated tier (five years or more); the tiers are exclusive. | `art404_penalty_tiers_iff`, `art404_penalty_tiers_negated_iff`, `art404_penalty_tiers_exclusive`, `art404_penalty_tiers_edges` |
| Article 404 basic fixed-term bounds | Up to five years is 6 to 60 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art404_basic_fixed_term_bounds_iff`, `art404_basic_fixed_term_bounds_negated_iff`, `art404_basic_fixed_term_bounds_edges` |
| Article 404 aggravated fixed-term bounds | Five years or more, capped at fifteen years by Article 45, is 60 to 180 months (Article 99 inclusive). | `art404_aggravated_fixed_term_bounds_iff`, `art404_aggravated_fixed_term_bounds_negated_iff`, `art404_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “tax authority personnel”, “favouritism and malpractice”, “tax due”, “major losses” and “especially major losses”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention — all determined by external norms or facts.

**Scope note.** The elements of Article 404 are “tax authority personnel engage in favouritism and malpractice ∧ (fail to levy ∨ levy less) ∧ cause major losses to state tax revenue”; the penalty has a basic and an especially-major-losses tier (mutually exclusive); fixed-term months follow Articles 45 and 99 (6–60, 60–180). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TaxUnderlevyMalpracticeCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TaxUnderlevyMalpracticeCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第404条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-tax-underlevy-malpractice.json`](../../../../data/semantic_coverage/criminal-tax-underlevy-malpractice.json).
