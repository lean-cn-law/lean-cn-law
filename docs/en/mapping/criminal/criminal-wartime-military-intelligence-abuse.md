## Criminal Law Art. 422: concealing or falsely reporting military intelligence; refusing or falsely transmitting military orders

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 422: intentionally concealing or falsely reporting military intelligence, or refusing to transmit or falsely transmitting military orders, to the detriment of military operations: three to ten years; causing major losses to battle or campaign: ten years or more, life imprisonment or death. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.WartimeMilitaryIntelligenceAbuseCrime` · namespace `CnLaw.Semantics.CriminalWartimeMilitaryIntelligenceAbuse`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 422 (elements) | (Conceals or falsely reports military intelligence ∨ refuses to transmit or falsely transmits military orders) ∧ harms military operations → elements established. | `art422_elements_iff`, `art422_elements_negated_iff`, `art422_elements_edges` |
| Article 422 (two penalty tiers) | Elements established ∧ no major losses → basic tier (three to ten years); elements established ∧ major losses to battle or campaign → aggravated tier (ten years or more, life imprisonment or death); the tiers are exclusive. | `art422_penalty_tiers_iff`, `art422_penalty_tiers_negated_iff`, `art422_penalty_tiers_exclusive`, `art422_penalty_tiers_edges` |
| Article 422 basic fixed-term bounds | Three to ten years is 36 to 120 months (Article 99 inclusive). | `art422_basic_fixed_term_bounds_iff`, `art422_basic_fixed_term_bounds_negated_iff`, `art422_basic_fixed_term_bounds_edges` |
| Article 422 aggravated fixed-term bounds | Ten years or more, capped at fifteen years by Article 45, is 120 to 180 months (Article 99 inclusive); life imprisonment and death not modeled here. | `art422_aggravated_fixed_term_bounds_iff`, `art422_aggravated_fixed_term_bounds_negated_iff`, `art422_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “intentionally concealing”, “falsely reporting military intelligence”, “refusing to transmit or falsely transmitting military orders”, “harms military operations” and “major losses”, and life imprisonment and death; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 422 are “(conceals or falsely reports military intelligence ∨ refuses or falsely transmits military orders) ∧ harms military operations”; the penalty has a basic and a major-losses tier (mutually exclusive); fixed-term months follow Articles 45 and 99 (36–120, 120–180); life imprisonment and death are not modeled. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.WartimeMilitaryIntelligenceAbuseCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/WartimeMilitaryIntelligenceAbuseCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第422条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-wartime-military-intelligence-abuse.json`](../../../../data/semantic_coverage/criminal-wartime-military-intelligence-abuse.json).
