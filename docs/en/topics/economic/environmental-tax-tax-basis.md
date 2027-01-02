# Tax basis: Environmental Protection Tax Law Art. 7

[中文](../../../topics/economic/environmental-tax-tax-basis.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxTaxBasis.lean) · [Mapping shard](../../mapping/economic/environmental-tax-tax-basis.md)

Article 7 determines the tax basis for four categories of taxable pollutants.

## Source and scope

- PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28).
- Does not duplicate existing `EnvironmentalTaxDischarge` and other modules.
- Not included: calculation of emission amounts, pollution equivalent quantities and excess decibels.

## Boundary checked by the model

- **Art. 7**: air pollutants by pollution equivalent quantity ∧ water pollutants by pollution equivalent quantity ∧ solid waste by discharge amount ∧ noise by excess decibels.

## Examples and boundaries

- Holds where all four methods hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **Conversion of pollution equivalent quantity**: conversion rules and relationship with Art. 8.
2. **Noise "exceeding the national standard"**: applicable standard and measurement specification.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 7 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxTaxBasis`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxTaxBasis.lean --check-downstream`: 14 candidates (14 valid, 0 invalid), 14/14 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
