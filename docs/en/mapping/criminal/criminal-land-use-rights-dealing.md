## Criminal Law Art. 228: illegally transferring or reselling land-use rights

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 228: for profit, violating land administration laws, illegally transferring or reselling land-use rights, in serious circumstances: up to three years or criminal detention, and/or a fine of 5% to 20% of the price; in especially serious circumstances: three to seven years and a fine of 5% to 20% of the price. Articles 45 and 99 support the month and ratio bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.LandUseRightsDealingCrime` · namespace `CnLaw.Semantics.CriminalLandUseRightsDealing`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 228 (elements) | For profit ∧ violates land management laws ∧ illegally transfers or resells land-use rights → elements established. | `art228_elements_iff`, `art228_elements_negated_iff`, `art228_elements_edges` |
| Article 228 (two penalty tiers) | Elements established ∧ serious ∧ not especially serious → basic tier; elements established ∧ especially serious → aggravated tier; the tiers are exclusive. | `art228_penalty_tiers_iff`, `art228_penalty_tiers_negated_iff`, `art228_penalty_tiers_exclusive`, `art228_penalty_tiers_edges` |
| Article 228 basic fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art228_basic_fixed_term_bounds_iff`, `art228_basic_fixed_term_bounds_negated_iff`, `art228_basic_fixed_term_bounds_edges` |
| Article 228 aggravated fixed-term bounds | Three to seven years is 36 to 84 months (Article 99 inclusive). | `art228_aggravated_fixed_term_bounds_iff`, `art228_aggravated_fixed_term_bounds_negated_iff`, `art228_aggravated_fixed_term_bounds_edges` |
| Article 228 fine ratio bounds | 5 × price ≤ 100 × fine ∧ 100 × fine ≤ 20 × price (5% to 20% of price, inclusive, in fen). | `art228_fine_ratio_bounds_iff`, `art228_fine_ratio_bounds_negated_iff`, `art228_fine_ratio_bounds_edges` |

**Outside this module.** The assessment of “for profit”, “violating land management laws”, “illegally transferring or reselling land-use rights”, “serious circumstances” and “especially serious circumstances”; criminal detention; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 228 are a three-way conjunction; the penalty tiers (serious vs especially serious) are exclusive (treating “especially serious” as a separate tier beyond “serious” per the statutory wording); fixed-term months follow Articles 45 and 99 (6–36, 36–84); the fine band is the closed 5%–20% interval of the price. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LandUseRightsDealingCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/LandUseRightsDealingCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第228条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-land-use-rights-dealing.json`](../../../../data/semantic_coverage/criminal-land-use-rights-dealing.json).
