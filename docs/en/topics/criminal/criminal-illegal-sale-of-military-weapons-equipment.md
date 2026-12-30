# Illegally selling or transferring military weapons and equipment: elements and fixed-term bounds under Criminal Law Art. 439

[中文](../../../topics/criminal/criminal-illegal-sale-of-military-weapons-equipment.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/IllegalSaleOfMilitaryWeaponsEquipmentCrime.lean) · [Mapping](../../mapping/criminal/criminal-illegal-sale-of-military-weapons-equipment.md)

Article 439 of the Criminal Law provides: illegally selling or transferring military weapons and equipment — three to ten years; selling or transferring a large quantity of weapons and equipment or other especially serious circumstances: ten years or more, life imprisonment or death.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 439; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “military weapons and equipment”, “illegally sells”, “transfers”, “large quantity of weapons and equipment” and “other especially serious circumstances”; life imprisonment and death; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 439 (elements)**: illegally sells military weapons and equipment ∨ transfers military weapons and equipment → elements established.
- **Article 439 (two penalty tiers)**: elements established and no aggravating circumstances → basic tier; elements established and sells or transfers a large quantity or other especially serious circumstances → aggravated tier; the tiers are exclusive.
- **Article 439 fixed-term bounds**: basic tier three to ten years = 36–120 months; aggravated tier ten years or more, capped at fifteen years by Article 45 = 120–180 months (life imprisonment and death not modeled).

## Examples and boundaries

- Alternative elements: either act established → established; both negated → negated; one undetermined with the other negated → undetermined; one undetermined with the other established → established.
- Exclusivity: when elements are established and aggravating circumstances are undetermined, both tiers are undetermined.
- Month bounds: in the 36–120 tier, 35 negated, 36 and 120 established, 121 negated; in the 120–180 tier, 119 negated, 120 and 180 established, 181 negated.

## Questions for legal review

1. **“Military weapons and equipment”**: scope.
2. **“Illegally sells” and “transfers”**: forms of conduct and their boundary.
3. **“Large quantity of weapons and equipment”**: the quantity threshold.
4. **“Other especially serious circumstances”**: the assessment standard.
5. **Application of life imprisonment and death**: not modeled; left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 439 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IllegalSaleOfMilitaryWeaponsEquipmentCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IllegalSaleOfMilitaryWeaponsEquipmentCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
