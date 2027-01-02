## Criminal Law Art. 440: disobeying orders and abandoning weapons and equipment

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 440: disobeying orders and abandoning weapons and equipment: up to five years or criminal detention; abandoning important or large quantities of weapons and equipment, or other serious circumstances: five years or more. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.AbandoningWeaponsEquipmentCrime` · namespace `CnLaw.Semantics.CriminalAbandoningWeaponsEquipment`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 440 (elements) | Disobeys orders ∧ abandons weapons and equipment → elements established. | `art440_elements_iff`, `art440_elements_negated_iff`, `art440_elements_edges` |
| Article 440 (two penalty tiers) | Elements established ∧ no aggravating circumstances → basic tier (up to five years or criminal detention); elements established ∧ abandons important or large quantities or other serious circumstances → aggravated tier (five years or more); the tiers are exclusive. | `art440_penalty_tiers_iff`, `art440_penalty_tiers_negated_iff`, `art440_penalty_tiers_exclusive`, `art440_penalty_tiers_edges` |
| Article 440 basic fixed-term bounds | Up to five years is 6 to 60 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art440_basic_fixed_term_bounds_iff`, `art440_basic_fixed_term_bounds_negated_iff`, `art440_basic_fixed_term_bounds_edges` |
| Article 440 aggravated fixed-term bounds | Five years or more, capped at fifteen years by Article 45, is 60 to 180 months (Article 99 inclusive). | `art440_aggravated_fixed_term_bounds_iff`, `art440_aggravated_fixed_term_bounds_negated_iff`, `art440_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “disobeying orders”, “abandoning”, “weapons and equipment”, “important or large quantities of weapons and equipment” and “other serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention — all determined by external norms or facts.

**Scope note.** The elements of Article 440 are “disobeys orders ∧ abandons weapons and equipment”; the penalty has a basic and an aggravated tier (mutually exclusive); fixed-term months follow Articles 45 and 99 (6–60, 60–180). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AbandoningWeaponsEquipmentCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AbandoningWeaponsEquipmentCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第440条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-abandoning-weapons-equipment.json`](../../../../data/semantic_coverage/criminal-abandoning-weapons-equipment.json).
