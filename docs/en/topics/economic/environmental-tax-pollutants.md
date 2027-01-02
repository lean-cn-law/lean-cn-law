# Definition of taxable pollutants: Environmental Protection Tax Law Art. 3

[中文](../../../topics/economic/environmental-tax-pollutants.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxPollutants.lean) · [Mapping shard](../../mapping/economic/environmental-tax-pollutants.md)

Article 3 defines the four statutory categories of taxable pollutants: air pollutants, water pollutants, solid waste and noise, as determined by the two attached tables.

## Source and scope

- PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28).
- Does not duplicate existing `EnvironmentalTaxDischarge` and other modules.
- Not included: whether a specific pollutant falls within the attached items and equivalent values.

## Boundary checked by the model

- **Art. 3**: air pollutants ∧ water pollutants ∧ solid waste ∧ noise all constitute taxable pollutants specified in the attached tables.

## Examples and boundaries

- Holds where all four categories hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **"Noise"**: whether specific types such as industrial, construction and transportation noise are included, and the link to the Noise Pollution Prevention Law.
2. **"Specified"**: whether taxable pollutant categories may be expanded by interpretation beyond the attached tables.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 3 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutants`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxPollutants.lean --check-downstream`: 14 candidates (14 valid, 0 invalid), 14/14 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
