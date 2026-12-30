## Criminal Law Art. 437: changing the allocation use of weapons and equipment without authorization

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 437: violating weapons equipment management regulations and changing the allocation use of weapons and equipment without authorization, causing serious consequences: up to three years or criminal detention; causing especially serious consequences: three to seven years. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.UnauthorizedWeaponsAllocationChangeCrime` · namespace `CnLaw.Semantics.CriminalUnauthorizedWeaponsAllocationChange`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 437 (elements) | Violates weapons equipment management regulations ∧ changes the allocation use of weapons and equipment without authorization ∧ causes serious consequences → elements established. | `art437_elements_iff`, `art437_elements_negated_iff`, `art437_elements_edges` |
| Article 437 (two penalty tiers) | Elements established ∧ consequences not especially serious → basic tier (up to three years or criminal detention); elements established ∧ especially serious consequences → aggravated tier (three to seven years); the tiers are exclusive. | `art437_penalty_tiers_iff`, `art437_penalty_tiers_negated_iff`, `art437_penalty_tiers_exclusive`, `art437_penalty_tiers_edges` |
| Article 437 basic fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art437_basic_fixed_term_bounds_iff`, `art437_basic_fixed_term_bounds_negated_iff`, `art437_basic_fixed_term_bounds_edges` |
| Article 437 aggravated fixed-term bounds | Three to seven years is 36 to 84 months (Article 99 inclusive). | `art437_aggravated_fixed_term_bounds_iff`, `art437_aggravated_fixed_term_bounds_negated_iff`, `art437_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “weapons equipment management regulations”, “changing the allocation use of weapons and equipment without authorization”, “serious consequences” and “especially serious consequences”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention — all determined by external norms or facts.

**Scope note.** The elements of Article 437 are a three-way conjunction; the penalty has a basic and an especially-serious-consequences tier (mutually exclusive); fixed-term months follow Articles 45 and 99 (6–36, 36–84). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.UnauthorizedWeaponsAllocationChangeCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/UnauthorizedWeaponsAllocationChangeCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第437条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-unauthorized-weapons-allocation-change.json`](../../../../data/semantic_coverage/criminal-unauthorized-weapons-allocation-change.json).
