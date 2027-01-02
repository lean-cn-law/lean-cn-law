# Disobeying orders and abandoning weapons and equipment: elements and fixed-term bounds under Criminal Law Art. 440

[中文](../../../topics/criminal/criminal-abandoning-weapons-equipment.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/AbandoningWeaponsEquipmentCrime.lean) · [Mapping](../../mapping/criminal/criminal-abandoning-weapons-equipment.md)

Article 440 of the Criminal Law provides: disobeying orders and abandoning weapons and equipment — up to five years or criminal detention; abandoning important or large quantities of weapons and equipment, or other serious circumstances: five years or more.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 440; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “disobeying orders”, “abandoning”, “weapons and equipment”, “important or large quantities of weapons and equipment” and “other serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention.

## Boundaries proved by the model

- **Article 440 (elements)**: disobeys orders ∧ abandons weapons and equipment → elements established.
- **Article 440 (two penalty tiers)**: elements established and no aggravating circumstances → basic tier; elements established and abandons important or large quantities or other serious circumstances → aggravated tier; the tiers are exclusive.
- **Article 440 fixed-term bounds**: basic tier up to five years = 6–60 months; aggravated tier five years or more, capped at fifteen years by Article 45 = 60–180 months.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.
- Exclusivity: when elements are established and aggravating circumstances are undetermined, both tiers are undetermined.
- Month bounds: in the 6–60 tier, 5 negated, 6 and 60 established, 61 negated; in the 60–180 tier, 59 negated, 60 and 180 established, 181 negated.

## Questions for legal review

1. **“Disobeying orders”**: boundary with disobeying orders in wartime (Article 421).
2. **“Abandoning weapons and equipment”**: forms of conduct.
3. **“Important or large quantities of weapons and equipment”**: the assessment standard.
4. **“Other serious circumstances”**: the assessment standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 440 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AbandoningWeaponsEquipmentCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AbandoningWeaponsEquipmentCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
