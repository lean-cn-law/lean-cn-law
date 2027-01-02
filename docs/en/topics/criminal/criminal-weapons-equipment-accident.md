# Accidents involving weapons and equipment: elements and fixed-term bounds under Criminal Law Art. 436

[中文](../../../topics/criminal/criminal-weapons-equipment-accident.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/WeaponsEquipmentAccidentCrime.lean) · [Mapping](../../mapping/criminal/criminal-weapons-equipment-accident.md)

Article 436 of the Criminal Law provides: violating regulations on the use of weapons and equipment, if the circumstances are serious, thereby causing a liability accident, serious injury or death, or other serious consequences — up to three years or criminal detention; if the consequences are especially serious: three to seven years.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 436; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “weapons equipment usage regulations”, “serious circumstances”, “liability accident”, “serious injury or death”, “other serious consequences” and “especially serious consequences”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention.

## Boundaries proved by the model

- **Article 436 (elements)**: violates weapons equipment usage regulations ∧ serious circumstances ∧ thereby causes a liability accident ∧ (serious injury or death ∨ other serious consequences) → elements established.
- **Article 436 (two penalty tiers)**: elements established and consequences not especially serious → basic tier; elements established and especially serious consequences → aggravated tier; the tiers are exclusive.
- **Article 436 fixed-term bounds**: basic tier up to three years = 6–36 months; aggravated tier three to seven years = 36–84 months.

## Examples and boundaries

- Conjunction plus alternative: where violation of weapons/equipment regulations, serious circumstances, and liability accident all hold, at least one of serious injury/death or other serious consequences established → established; any of those three common conditions negated, or both consequences negated → negated; where all three common conditions hold, one consequence undetermined and the other established → established, one consequence undetermined and the other negated → undetermined.
- Exclusivity: when elements are established and especially serious consequences are undetermined, both tiers are undetermined.
- Month bounds: in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated; in the 36–84 tier, 35 negated, 36 and 84 established, 85 negated.

## Questions for legal review

1. **“Weapons equipment usage regulations”**: scope.
2. **“Liability accident”**: the assessment standard and causation.
3. **“Serious injury or death” and “other serious consequences”**: the assessment standard.
4. **“Especially serious consequences”**: the assessment standard.
5. **Concurrence with negligent injury or death and other offences**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 436 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.WeaponsEquipmentAccidentCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/WeaponsEquipmentAccidentCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
