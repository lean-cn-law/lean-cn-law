## Criminal Law Art. 202: resisting tax payment

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 202: refusing to pay tax by violence or threats: up to three years or criminal detention, and a fine of 1 to 5 times the unpaid tax; if the circumstances are serious: three to seven years and a fine of 1 to 5 times the unpaid tax. Articles 45 and 99 support the month and fine multiple bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.TaxResistanceCrime` · namespace `CnLaw.Semantics.CriminalTaxResistance`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 202 (elements) | Violence or threats ∧ refuses to pay tax → elements established. | `art202_elements_iff`, `art202_elements_negated_iff`, `art202_elements_edges` |
| Article 202 (two penalty tiers) | Elements established ∧ circumstances not serious → basic tier (up to three years or criminal detention); elements established ∧ serious circumstances → aggravated tier (three to seven years); the tiers are exclusive. | `art202_penalty_tiers_iff`, `art202_penalty_tiers_negated_iff`, `art202_penalty_tiers_exclusive`, `art202_penalty_tiers_edges` |
| Article 202 basic fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art202_basic_fixed_term_bounds_iff`, `art202_basic_fixed_term_bounds_negated_iff`, `art202_basic_fixed_term_bounds_edges` |
| Article 202 aggravated fixed-term bounds | Three to seven years is 36 to 84 months (Article 99 inclusive). | `art202_aggravated_fixed_term_bounds_iff`, `art202_aggravated_fixed_term_bounds_negated_iff`, `art202_aggravated_fixed_term_bounds_edges` |
| Article 202 fine multiple bounds | Unpaid tax ≤ fine ∧ fine ≤ 5 × unpaid tax (1 to 5 times, inclusive, in fen). | `art202_fine_ratio_bounds_iff`, `art202_fine_ratio_bounds_negated_iff`, `art202_fine_ratio_bounds_edges` |

**Outside this module.** The assessment of “violence or threats”, “refusing to pay tax” and “serious circumstances”; criminal detention; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 202 are a two-way conjunction; the penalty has a basic and a serious-circumstances tier (mutually exclusive); fixed-term months follow Articles 45 and 99 (6–36, 36–84); the fine band is the closed 1–5 times interval of the unpaid tax. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TaxResistanceCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TaxResistanceCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第202条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-tax-resistance.json`](../../../../data/semantic_coverage/criminal-tax-resistance.json).
