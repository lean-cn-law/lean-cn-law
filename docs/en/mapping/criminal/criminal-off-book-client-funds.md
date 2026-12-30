## Criminal Law Art. 187: taking client funds off the books

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 187: bank or other financial institution staff who take client funds off the books, where the amount is huge or major losses are caused: up to five years or criminal detention, and a fine of 20,000 yuan or more but 200,000 yuan or less; where the amount is especially huge or especially major losses are caused: five years or more and a fine of 50,000 yuan or more but 500,000 yuan or less. Articles 45 and 99 support the month and fine bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.OffBookClientFundsCrime` · namespace `CnLaw.Semantics.CriminalOffBookClientFunds`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 187 para. 1 (elements) | Staff of a bank or other financial institution ∧ takes client funds off the books ∧ (huge amount or major losses) → elements established. | `art187_elements_iff`, `art187_elements_negated_iff`, `art187_elements_edges` |
| Article 187 para. 1 (two penalty tiers) | Elements established ∧ not especially serious → basic tier (up to five years or criminal detention and a 20,000–200,000 yuan fine); elements established ∧ especially serious → aggravated tier (five years or more and a 50,000–500,000 yuan fine); the tiers are exclusive. | `art187_penalty_tiers_iff`, `art187_penalty_tiers_negated_iff`, `art187_penalty_tiers_exclusive`, `art187_penalty_tiers_edges` |
| Article 187 basic fixed-term bounds | Up to five years is 6 to 60 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art187_basic_fixed_term_bounds_iff`, `art187_basic_fixed_term_bounds_negated_iff`, `art187_basic_fixed_term_bounds_edges` |
| Article 187 aggravated fixed-term bounds | Five years or more, capped at fifteen years by Article 45, is 60 to 180 months (Article 99 inclusive). | `art187_aggravated_fixed_term_bounds_iff`, `art187_aggravated_fixed_term_bounds_negated_iff`, `art187_aggravated_fixed_term_bounds_edges` |
| Article 187 basic fine bounds | 2,000,000 fen to 20,000,000 fen (20,000 yuan or more up to 200,000 yuan, inclusive; 1 yuan = 100 fen). | `art187_basic_fine_bounds_iff`, `art187_basic_fine_bounds_negated_iff`, `art187_basic_fine_bounds_edges` |
| Article 187 aggravated fine bounds | 5,000,000 fen to 50,000,000 fen (50,000 yuan or more up to 500,000 yuan, inclusive; 1 yuan = 100 fen). | `art187_aggravated_fine_bounds_iff`, `art187_aggravated_fine_bounds_negated_iff`, `art187_aggravated_fine_bounds_edges` |

**Outside this module.** The assessment of “staff of a bank or other financial institution”, “taking client funds off the books”, “huge amount, major losses” and “especially huge, especially major losses”; criminal detention; para. 2 unit crime; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 187 para. 1 are a three-way conjunction; the penalty has a basic and an especially-serious tier (mutually exclusive); fixed-term months follow Articles 45 and 99 (6–60, 60–180); the fine bands are 2,000,000–20,000,000 fen and 5,000,000–50,000,000 fen. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.OffBookClientFundsCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/OffBookClientFundsCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第187条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-off-book-client-funds.json`](../../../../data/semantic_coverage/criminal-off-book-client-funds.json).
