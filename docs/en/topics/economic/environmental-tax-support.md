# Encouraging environmental investment and supporting automatic monitoring equipment: Environmental Protection Tax Law Art. 24

[中文](../../../topics/economic/environmental-tax-support.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxSupport.lean) · [Mapping shard](../../mapping/economic/environmental-tax-support.md)

Article 24 requires people's governments at all levels to encourage taxpayers to increase investment in environmental protection construction and to provide financial and policy support for pollutant automatic monitoring equipment investment.

## Source and scope

- PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28).
- Does not duplicate existing `EnvironmentalTaxDischarge` and other modules.
- Not included: encouragement, construction investment and financial/policy support findings.

## Boundary checked by the model

- **Art. 24**: encourage taxpayer investment in environmental construction ∧ financial support for automatic monitoring equipment investment ∧ policy support for the same investment.

## Examples and boundaries

- Holds where all three requirements hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **"Financial and policy support"**: alignment with fiscal subsidies and tax preferences.
2. **"Pollutant automatic monitoring equipment"**: whether it must meet national rules and monitoring specifications.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 24 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxSupport`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxSupport.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
