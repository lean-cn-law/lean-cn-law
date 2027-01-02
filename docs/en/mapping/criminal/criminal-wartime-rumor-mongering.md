## Criminal Law Art. 378: spreading rumors to mislead in wartime

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 378: spreading rumors in wartime to mislead people and disturbing military morale: up to three years, criminal detention or public surveillance; if the circumstances are serious: three to ten years. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.WartimeRumorMongeringCrime` · namespace `CnLaw.Semantics.CriminalWartimeRumorMongering`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 378 (elements) | Spreads rumors to mislead in wartime ∧ disturbs military morale → elements established. | `art378_elements_iff`, `art378_elements_negated_iff`, `art378_elements_edges` |
| Article 378 (two penalty tiers) | Elements established ∧ not serious circumstances → basic tier (up to three years, criminal detention or public surveillance); elements established ∧ serious circumstances → aggravated tier (three to ten years); the tiers are exclusive. | `art378_penalty_tiers_iff`, `art378_penalty_tiers_negated_iff`, `art378_penalty_tiers_exclusive`, `art378_penalty_tiers_edges` |
| Article 378 basic fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention and public surveillance not modeled here. | `art378_basic_fixed_term_bounds_iff`, `art378_basic_fixed_term_bounds_negated_iff`, `art378_basic_fixed_term_bounds_edges` |
| Article 378 aggravated fixed-term bounds | Three to ten years is 36 to 120 months (Article 99 inclusive). | `art378_aggravated_fixed_term_bounds_iff`, `art378_aggravated_fixed_term_bounds_negated_iff`, `art378_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “wartime”, “spreading rumors to mislead”, “disturbing military morale” and “serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention and public surveillance — all determined by external norms or facts.

**Scope note.** The elements of Article 378 are “spreads rumors to mislead in wartime ∧ disturbs military morale”; the penalty has a basic and an aggravated tier (mutually exclusive); fixed-term months follow Articles 45 and 99 (6–36, 36–120). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.WartimeRumorMongeringCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/WartimeRumorMongeringCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第378条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-wartime-rumor-mongering.json`](../../../../data/semantic_coverage/criminal-wartime-rumor-mongering.json).
