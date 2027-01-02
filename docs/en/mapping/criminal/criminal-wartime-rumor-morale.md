## Criminal Law Art. 433: spreading rumors to mislead and shaking military morale in wartime

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 433: spreading rumors in wartime to mislead and shaking military morale: up to three years; if the circumstances are serious: three to ten years; if the circumstances are especially serious: ten years or more, or life imprisonment. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.WartimeRumorMoraleCrime` · namespace `CnLaw.Semantics.CriminalWartimeRumorMorale`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 433 (elements) | Spreads rumors in wartime ∧ shakes military morale → elements established. | `art433_elements_iff`, `art433_elements_negated_iff`, `art433_elements_edges` |
| Article 433 (aggravating tiers) | Elements established ∧ serious circumstances ∧ not especially serious → serious tier (three to ten years); elements established ∧ serious circumstances ∧ especially serious → especially-serious tier (ten years or more, or life imprisonment); the tiers are exclusive. | `art433_serious_tiers_iff`, `art433_serious_tiers_negated_iff`, `art433_serious_tiers_exclusive`, `art433_serious_tiers_edges` |
| Article 433 basic fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); the basic tier does not include criminal detention. | `art433_basic_fixed_term_bounds_iff`, `art433_basic_fixed_term_bounds_negated_iff`, `art433_basic_fixed_term_bounds_edges` |
| Article 433 serious fixed-term bounds | Three to ten years is 36 to 120 months (Article 99 inclusive). | `art433_serious_fixed_term_bounds_iff`, `art433_serious_fixed_term_bounds_negated_iff`, `art433_serious_fixed_term_bounds_edges` |
| Article 433 especially serious fixed-term bounds | Ten years or more, capped at fifteen years by Article 45, is 120 to 180 months (Article 99 inclusive); life imprisonment not modeled here. | `art433_especially_serious_fixed_term_bounds_iff`, `art433_especially_serious_fixed_term_bounds_negated_iff`, `art433_especially_serious_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “wartime”, “spreading rumors to mislead”, “shaking military morale”, “serious circumstances” and “especially serious circumstances”; life imprisonment; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 433 are “spreads rumors in wartime ∧ shakes military morale”; the penalty has a basic, a serious and an especially serious tier; the aggravating-tiers model treats “serious ∧ not especially serious” as the serious tier and “serious ∧ especially serious” as the especially-serious tier (mutually exclusive; the model assumes especially serious presupposes serious); fixed-term months follow Articles 45 and 99 (6–36, 36–120, 120–180). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.WartimeRumorMoraleCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/WartimeRumorMoraleCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第433条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-wartime-rumor-morale.json`](../../../../data/semantic_coverage/criminal-wartime-rumor-morale.json).
