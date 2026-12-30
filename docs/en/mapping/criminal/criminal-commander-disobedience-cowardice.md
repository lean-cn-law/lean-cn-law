## Criminal Law Art. 428: commanders disobeying orders, shrinking from battle or being passive in operations

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 428: commanders who disobey orders, shrink from battle and are passive in operations, causing serious consequences: up to five years; causing major losses to battle or campaign or other especially serious circumstances: five years or more. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.CommanderDisobedienceCowardiceCrime` · namespace `CnLaw.Semantics.CriminalCommanderDisobedienceCowardice`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 428 (elements) | Commander disobeys orders ∧ shrinks from battle and is passive in operations ∧ causes serious consequences → elements established. | `art428_elements_iff`, `art428_elements_negated_iff`, `art428_elements_edges` |
| Article 428 (two penalty tiers) | Elements established ∧ no aggravating circumstances → basic tier (up to five years); elements established ∧ major losses to battle or campaign or other especially serious circumstances → aggravated tier (five years or more); the tiers are exclusive. | `art428_penalty_tiers_iff`, `art428_penalty_tiers_negated_iff`, `art428_penalty_tiers_exclusive`, `art428_penalty_tiers_edges` |
| Article 428 basic fixed-term bounds | Up to five years is 6 to 60 months (Article 45 six-month floor; Article 99 inclusive); the basic tier does not include criminal detention. | `art428_basic_fixed_term_bounds_iff`, `art428_basic_fixed_term_bounds_negated_iff`, `art428_basic_fixed_term_bounds_edges` |
| Article 428 aggravated fixed-term bounds | Five years or more, capped at fifteen years by Article 45, is 60 to 180 months (Article 99 inclusive). | `art428_aggravated_fixed_term_bounds_iff`, `art428_aggravated_fixed_term_bounds_negated_iff`, `art428_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “commanders”, “disobeying orders”, “shrinking from battle”, “being passive in operations”, “serious consequences”, “major losses” and “other especially serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 428 are a three-way conjunction; the penalty has a basic and an aggravated tier (mutually exclusive); the basic tier provides only up to five years (no criminal detention); fixed-term months follow Articles 45 and 99 (6–60, 60–180). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CommanderDisobedienceCowardiceCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CommanderDisobedienceCowardiceCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第428条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-commander-disobedience-cowardice.json`](../../../../data/semantic_coverage/criminal-commander-disobedience-cowardice.json).
