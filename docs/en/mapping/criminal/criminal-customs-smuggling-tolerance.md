## Criminal Law Art. 411: tolerating smuggling

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 411: customs personnel who engage in favouritism and malpractice, tolerate smuggling, if the circumstances are serious: up to five years or criminal detention; if the circumstances are especially serious: five years or more. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.CustomsSmugglingToleranceCrime` · namespace `CnLaw.Semantics.CriminalCustomsSmugglingTolerance`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 411 (elements) | Customs personnel engage in favouritism and malpractice ∧ tolerate smuggling ∧ serious circumstances → elements established. | `art411_elements_iff`, `art411_elements_negated_iff`, `art411_elements_edges` |
| Article 411 (two penalty tiers) | Elements established ∧ not especially serious circumstances → serious-circumstances tier (up to five years or criminal detention); elements established ∧ especially serious circumstances → especially-serious tier (five years or more); the tiers are exclusive. | `art411_penalty_tiers_iff`, `art411_penalty_tiers_negated_iff`, `art411_penalty_tiers_exclusive`, `art411_penalty_tiers_edges` |
| Article 411 basic fixed-term bounds | Up to five years is 6 to 60 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art411_basic_fixed_term_bounds_iff`, `art411_basic_fixed_term_bounds_negated_iff`, `art411_basic_fixed_term_bounds_edges` |
| Article 411 especially serious fixed-term bounds | Five years or more, capped at fifteen years by Article 45, is 60 to 180 months (Article 99 inclusive). | `art411_aggravated_fixed_term_bounds_iff`, `art411_aggravated_fixed_term_bounds_negated_iff`, `art411_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “customs personnel”, “favouritism and malpractice”, “tolerating smuggling”, “serious circumstances” and “especially serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention — all determined by external norms or facts.

**Scope note.** The elements of Article 411 are a three-way conjunction; the penalty has a serious-circumstances tier and an especially-serious tier (mutually exclusive); fixed-term months follow Articles 45 and 99 (6–60, 60–180). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CustomsSmugglingToleranceCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CustomsSmugglingToleranceCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第411条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-customs-smuggling-tolerance.json`](../../../../data/semantic_coverage/criminal-customs-smuggling-tolerance.json).
