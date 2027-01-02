## Criminal Law Art. 112: aiding the enemy

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 112: supplying weapons, equipment or military supplies to the enemy in wartime: ten years or more, or life imprisonment; if the circumstances are relatively minor: three to ten years. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.AidingEnemyCrime` · namespace `CnLaw.Semantics.CriminalAidingEnemy`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 112 (elements) | In wartime ∧ supplies the enemy with weapons, equipment or military supplies → elements established. | `art112_elements_iff`, `art112_elements_negated_iff`, `art112_elements_edges` |
| Article 112 (two penalty tiers) | Elements established ∧ circumstances not relatively minor → basic tier (ten years or more, or life imprisonment); elements established ∧ relatively minor circumstances → minor tier (three to ten years); the tiers are exclusive. | `art112_penalty_tiers_iff`, `art112_penalty_tiers_negated_iff`, `art112_penalty_tiers_exclusive`, `art112_penalty_tiers_edges` |
| Article 112 basic fixed-term bounds | Ten years or more, capped at fifteen years by Article 45, is 120 to 180 months (Article 99 inclusive); life imprisonment not modeled here. | `art112_basic_fixed_term_bounds_iff`, `art112_basic_fixed_term_bounds_negated_iff`, `art112_basic_fixed_term_bounds_edges` |
| Article 112 minor fixed-term bounds | Three to ten years is 36 to 120 months (Article 99 inclusive). | `art112_minor_fixed_term_bounds_iff`, `art112_minor_fixed_term_bounds_negated_iff`, `art112_minor_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “wartime”, “supplying the enemy with weapons, equipment or military supplies”, “aiding the enemy” and “relatively minor circumstances”; life imprisonment; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 112 are a two-way conjunction; the penalty has a basic and a relatively-minor-circumstances tier (mutually exclusive); fixed-term months follow Articles 45 and 99 (120–180, 36–120). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AidingEnemyCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AidingEnemyCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第112条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-aiding-enemy.json`](../../../../data/semantic_coverage/criminal-aiding-enemy.json).
