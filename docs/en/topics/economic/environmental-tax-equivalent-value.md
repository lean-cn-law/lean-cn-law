# Pollution equivalent quantity and equivalent values: Environmental Protection Tax Law Art. 8

[中文](../../../topics/economic/environmental-tax-equivalent-value.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxEquivalentValue.lean) · [Mapping shard](../../mapping/economic/environmental-tax-equivalent-value.md)

Article 8 provides that the pollution equivalent quantity is calculated by dividing emission amount by the pollution equivalent value, and specific equivalent values follow the attached Taxable Pollutants and Equivalent Values Table.

## Source and scope

- PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28).
- Does not duplicate existing `EnvironmentalTaxDischarge` and other modules.
- Not included: determination of emission amounts, equivalent values and calculation results.

## Boundary checked by the model

- **Art. 8**: air pollutant pollution equivalent quantity calculated by emission divided by equivalent value ∧ water pollutant pollution equivalent quantity calculated by emission divided by equivalent value ∧ specific equivalent values implemented according to the attached table.

## Examples and boundaries

- Holds where all three requirements hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **Rounding of division results**: whether pollution equivalent quantities retain decimals and the rounding rule.
2. **Table entries**: whether pollutants not listed in the attached table are taxable pollutants.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 8 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxEquivalentValue`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxEquivalentValue.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
