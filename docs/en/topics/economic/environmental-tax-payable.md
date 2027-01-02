# Calculation of payable tax amount: Environmental Protection Tax Law Art. 11

[中文](../../../topics/economic/environmental-tax-payable.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxPayable.lean) · [Mapping shard](../../mapping/economic/environmental-tax-payable.md)

Article 11 provides the calculation methods for payable environmental protection tax for four categories of taxable pollutants.

## Source and scope

- PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28).
- Does not duplicate existing `EnvironmentalTaxDischarge` and other modules.
- Not included: numerical determination of equivalent quantities, discharge amounts, excess decibels and tax amounts.

## Boundary checked by the model

- **Art. 11**: air equivalent quantity × tax amount ∧ water equivalent quantity × tax amount ∧ solid waste discharge × tax amount ∧ noise excess decibels corresponding tax amount.

## Examples and boundaries

- Holds where all four rules hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **"Applicable tax amount"**: relation between local tax amounts and the attached schedule ranges.
2. **Noise "corresponding applicable tax amount"**: how applicable tax amounts correspond to excess decibels.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 11 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPayable`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxPayable.lean --check-downstream`: 14 candidates (14 valid, 0 invalid), 14/14 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
