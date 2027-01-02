## Criminal Law Art. 423: surrender

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 423: paragraph 1 — fearing death on the battlefield and voluntarily laying down arms to surrender to the enemy: three to ten years; if the circumstances are serious: ten years or more, or life imprisonment. Paragraph 2 — serving the enemy after surrender: ten years or more, life imprisonment or death. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.SurrenderCrime` · namespace `CnLaw.Semantics.CriminalSurrender`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 423 para. 1 (elements) | Fears death on the battlefield ∧ voluntarily lays down arms to surrender to the enemy → elements established. | `art423_elements_iff`, `art423_elements_negated_iff`, `art423_elements_edges` |
| Article 423 para. 1 (two penalty tiers) | Elements established ∧ circumstances not serious → basic tier (three to ten years); elements established ∧ serious circumstances → aggravated tier (ten years or more, or life imprisonment); the tiers are exclusive. | `art423_penalty_tiers_iff`, `art423_penalty_tiers_negated_iff`, `art423_penalty_tiers_exclusive`, `art423_penalty_tiers_edges` |
| Article 423 para. 1 basic fixed-term bounds | Three to ten years is 36 to 120 months (Article 99 inclusive). | `art423_basic_fixed_term_bounds_iff`, `art423_basic_fixed_term_bounds_negated_iff`, `art423_basic_fixed_term_bounds_edges` |
| Article 423 para. 1 aggravated fixed-term bounds | Ten years or more, capped at fifteen years by Article 45, is 120 to 180 months (Article 99 inclusive); life imprisonment not modeled here. | `art423_aggravated_fixed_term_bounds_iff`, `art423_aggravated_fixed_term_bounds_negated_iff`, `art423_aggravated_fixed_term_bounds_edges` |
| Article 423 para. 2 (elements) | Surrenders ∧ serves the enemy after surrender → elements established. | `art423_serving_enemy_elements_iff`, `art423_serving_enemy_elements_negated_iff`, `art423_serving_enemy_elements_edges` |
| Article 423 para. 2 fixed-term bounds | Ten years or more, capped at fifteen years by Article 45, is 120 to 180 months (Article 99 inclusive); life imprisonment and death not modeled here. | `art423_serving_enemy_fixed_term_bounds_iff`, `art423_serving_enemy_fixed_term_bounds_negated_iff`, `art423_serving_enemy_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “battlefield”, “fearing death”, “voluntarily laying down arms to surrender to the enemy”, “serious circumstances” and “serving the enemy”; life imprisonment and death; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** Paragraph 1 elements are “fears death on the battlefield ∧ voluntarily lays down arms to surrender to the enemy”, with a basic and a serious-circumstances tier (mutually exclusive); paragraph 2 elements are “surrenders ∧ serves the enemy after surrender”, with ten years or more, life imprisonment or death (the model covers only the ten-years-or-more fixed term, 120–180 months); fixed-term months follow Articles 45 and 99 (36–120, 120–180). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SurrenderCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SurrenderCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第423条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-surrender.json`](../../../../data/semantic_coverage/criminal-surrender.json).
