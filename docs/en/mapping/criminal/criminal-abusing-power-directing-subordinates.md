## Criminal Law Art. 427: abusing power to direct subordinates to breach their duties

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 427: abusing one's power to direct subordinates to engage in activities that breach their duties, causing serious consequences: up to five years or criminal detention; if the circumstances are especially serious: five to ten years. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.AbusingPowerDirectingSubordinatesCrime` · namespace `CnLaw.Semantics.CriminalAbusingPowerDirectingSubordinates`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 427 (elements) | Abuses power to direct subordinates to engage in activities breaching their duties ∧ causes serious consequences → elements established. | `art427_elements_iff`, `art427_elements_negated_iff`, `art427_elements_edges` |
| Article 427 (two penalty tiers) | Elements established ∧ not especially serious circumstances → basic tier (up to five years or criminal detention); elements established ∧ especially serious circumstances → aggravated tier (five to ten years); the tiers are exclusive. | `art427_penalty_tiers_iff`, `art427_penalty_tiers_negated_iff`, `art427_penalty_tiers_exclusive`, `art427_penalty_tiers_edges` |
| Article 427 basic fixed-term bounds | Up to five years is 6 to 60 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art427_basic_fixed_term_bounds_iff`, `art427_basic_fixed_term_bounds_negated_iff`, `art427_basic_fixed_term_bounds_edges` |
| Article 427 aggravated fixed-term bounds | Five to ten years is 60 to 120 months (Article 99 inclusive). | `art427_aggravated_fixed_term_bounds_iff`, `art427_aggravated_fixed_term_bounds_negated_iff`, `art427_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “abusing power”, “directing subordinates”, “activities breaching duties”, “serious consequences” and “especially serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention — all determined by external norms or facts.

**Scope note.** The elements of Article 427 are a two-way conjunction (abusing power to direct subordinates to breach duties ∧ serious consequences); the penalty has a basic and an especially-serious tier (mutually exclusive); fixed-term months follow Articles 45 and 99 (6–60, 60–120). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AbusingPowerDirectingSubordinatesCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AbusingPowerDirectingSubordinatesCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第427条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-abusing-power-directing-subordinates.json`](../../../../data/semantic_coverage/criminal-abusing-power-directing-subordinates.json).
