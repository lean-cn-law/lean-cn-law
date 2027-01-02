## Criminal Law Art. 424: deserting before battle in wartime

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 424: deserting before battle in wartime: up to three years; if the circumstances are serious: three to ten years; causing heavy losses to a battle or campaign: ten years or more, life imprisonment or death. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.DesertionBeforeBattleCrime` · namespace `CnLaw.Semantics.CriminalDesertionBeforeBattle`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 424 (elements) | In wartime ∧ deserts before battle → elements established. | `art424_elements_iff`, `art424_elements_negated_iff`, `art424_elements_edges` |
| Article 424 (aggravating tiers) | Elements established ∧ serious circumstances ∧ no major loss → serious tier (three to ten years); elements established ∧ causes heavy losses to a battle or campaign → major-loss tier (ten years or more, life imprisonment or death); the tiers are exclusive (the third tier does not presuppose serious circumstances). | `art424_tiers_iff`, `art424_tiers_negated_iff`, `art424_tiers_exclusive`, `art424_tiers_edges` |
| Article 424 basic fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); the basic tier does not include criminal detention. | `art424_basic_fixed_term_bounds_iff`, `art424_basic_fixed_term_bounds_negated_iff`, `art424_basic_fixed_term_bounds_edges` |
| Article 424 serious fixed-term bounds | Three to ten years is 36 to 120 months (Article 99 inclusive). | `art424_serious_fixed_term_bounds_iff`, `art424_serious_fixed_term_bounds_negated_iff`, `art424_serious_fixed_term_bounds_edges` |
| Article 424 major-loss fixed-term bounds | Ten years or more, capped at fifteen years by Article 45, is 120 to 180 months (Article 99 inclusive); life imprisonment and death not modeled here. | `art424_major_loss_fixed_term_bounds_iff`, `art424_major_loss_fixed_term_bounds_negated_iff`, `art424_major_loss_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “wartime”, “deserting before battle”, “serious circumstances” and “causing heavy losses to a battle or campaign”; life imprisonment and death; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 424 are “in wartime ∧ deserts before battle”; the penalty has a basic, a serious and a major-loss tier; the aggravating-tiers model treats “serious ∧ no major loss” as the serious tier and “elements established ∧ causes heavy losses” as the major-loss tier (mutually exclusive; the third tier does not presuppose serious circumstances); fixed-term months follow Articles 45 and 99 (6–36, 36–120, 120–180). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DesertionBeforeBattleCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DesertionBeforeBattleCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第424条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-desertion-before-battle.json`](../../../../data/semantic_coverage/criminal-desertion-before-battle.json).
