## Criminal Law Art. 108: defection to the enemy and betrayal

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 108: defection to the enemy and betrayal: three to ten years; if the circumstances are serious, or the offender leads armed forces personnel, people's police or militia members to defect to the enemy: ten years or more, or life imprisonment. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.DefectionToEnemyCrime` · namespace `CnLaw.Semantics.CriminalDefectionToEnemy`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 108 (elements) | Defects to the enemy ∧ betrays → elements established. | `art108_elements_iff`, `art108_elements_negated_iff`, `art108_elements_edges` |
| Article 108 (two penalty tiers) | Elements established ∧ not aggravated → basic tier (three to ten years); elements established ∧ serious circumstances or leads armed forces personnel, people's police or militia to defect → aggravated tier (ten years or more, or life imprisonment); the tiers are exclusive. | `art108_penalty_tiers_iff`, `art108_penalty_tiers_negated_iff`, `art108_penalty_tiers_exclusive`, `art108_penalty_tiers_edges` |
| Article 108 basic fixed-term bounds | Three to ten years is 36 to 120 months (Article 99 inclusive). | `art108_basic_fixed_term_bounds_iff`, `art108_basic_fixed_term_bounds_negated_iff`, `art108_basic_fixed_term_bounds_edges` |
| Article 108 aggravated fixed-term bounds | Ten years or more, capped at fifteen years by Article 45, is 120 to 180 months (Article 99 inclusive); life imprisonment not modeled here. | `art108_aggravated_fixed_term_bounds_iff`, `art108_aggravated_fixed_term_bounds_negated_iff`, `art108_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “defecting to the enemy”, “betrayal”, “serious circumstances” and “leading armed forces personnel, people's police or militia to defect”; life imprisonment; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 108 are “defects to the enemy ∧ betrays” (splitting the statutory phrase “投敌叛变” into two elements); the penalty has a basic and an aggravated tier (mutually exclusive); fixed-term months follow Articles 45 and 99 (36–120, 120–180). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DefectionToEnemyCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DefectionToEnemyCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第108条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-defection-to-enemy.json`](../../../../data/semantic_coverage/criminal-defection-to-enemy.json).
