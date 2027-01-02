# Calculation methods and order for emission amounts and decibels: Environmental Protection Tax Law Art. 10

[中文](../../../topics/economic/environmental-tax-calculation-methods.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxCalculationMethods.lean) · [Mapping shard](../../mapping/economic/environmental-tax-calculation-methods.md)

Article 10 provides four methods and their order for calculating emission amounts and noise decibels: automatic monitoring, monitoring agency data, discharge coefficients and material balance, and provincial sampling estimation verification.

## Source and scope

- PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28).
- Does not duplicate existing `EnvironmentalTaxDischarge` and other modules.
- Not included: findings on conditions, monitoring data, discharge coefficients, material balance and sampling results.

## Boundary checked by the model

- **Art. 10**: automatic monitoring equipment installed → automatic monitoring data ∧ not installed → agency data ∧ no monitoring conditions → coefficients and material balance ∧ cannot use items 1–3 → provincial sampling estimation verification.

## Examples and boundaries

- Holds where all four conditional norms hold; negated where a condition holds but its corresponding method is negated; an unestablished condition is treated as not triggered; undetermined values propagate under strong Kleene semantics.

## Questions for legal review

1. **"Automatic monitoring equipment meeting national rules and monitoring specifications"**: compliance standard and consequences of non-compliance.
2. **"Cannot calculate by items 1–3"**: authority and procedure for determining inability.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 10 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxCalculationMethods`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxCalculationMethods.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
