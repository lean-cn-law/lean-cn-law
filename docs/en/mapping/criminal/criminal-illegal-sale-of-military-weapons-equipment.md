## Criminal Law Art. 439: illegally selling or transferring military weapons and equipment

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 439: illegally selling or transferring military weapons and equipment: three to ten years; selling or transferring a large quantity of weapons and equipment or other especially serious circumstances: ten years or more, life imprisonment or death. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.IllegalSaleOfMilitaryWeaponsEquipmentCrime` · namespace `CnLaw.Semantics.CriminalIllegalSaleOfMilitaryWeaponsEquipment`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 439 (elements) | Illegally sells military weapons and equipment ∨ transfers military weapons and equipment → elements established. | `art439_elements_iff`, `art439_elements_negated_iff`, `art439_elements_edges` |
| Article 439 (two penalty tiers) | Elements established ∧ no aggravating circumstances → basic tier (three to ten years); elements established ∧ sells or transfers a large quantity or other especially serious circumstances → aggravated tier (ten years or more, life imprisonment or death); the tiers are exclusive. | `art439_penalty_tiers_iff`, `art439_penalty_tiers_negated_iff`, `art439_penalty_tiers_exclusive`, `art439_penalty_tiers_edges` |
| Article 439 basic fixed-term bounds | Three to ten years is 36 to 120 months (Article 99 inclusive). | `art439_basic_fixed_term_bounds_iff`, `art439_basic_fixed_term_bounds_negated_iff`, `art439_basic_fixed_term_bounds_edges` |
| Article 439 aggravated fixed-term bounds | Ten years or more, capped at fifteen years by Article 45, is 120 to 180 months (Article 99 inclusive); life imprisonment and death not modeled here. | `art439_aggravated_fixed_term_bounds_iff`, `art439_aggravated_fixed_term_bounds_negated_iff`, `art439_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “military weapons and equipment”, “illegally sells”, “transfers”, “large quantity of weapons and equipment” and “other especially serious circumstances”, and life imprisonment and death; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 439 are two alternative acts; the penalty has a basic and an aggravated tier (mutually exclusive); fixed-term months follow Articles 45 and 99 (36–120, 120–180); life imprisonment and death are not modeled. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IllegalSaleOfMilitaryWeaponsEquipmentCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IllegalSaleOfMilitaryWeaponsEquipmentCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第439条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-illegal-sale-of-military-weapons-equipment.json`](../../../../data/semantic_coverage/criminal-illegal-sale-of-military-weapons-equipment.json).
