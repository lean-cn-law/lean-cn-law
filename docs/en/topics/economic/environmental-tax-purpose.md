# Legislative purpose: Environmental Protection Tax Law Art. 1

[中文](../../../topics/economic/environmental-tax-purpose.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxPurpose.lean) · [Mapping shard](../../mapping/economic/environmental-tax-purpose.md)

Article 1 states the legislative purposes of the Law: to protect and improve the environment, reduce pollutant emissions, and promote ecological civilization construction.

## Source and scope

- PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28).
- Does not duplicate existing `EnvironmentalTaxDischarge` and other modules.
- Not included: specific findings on realisation of the three purposes.

## Boundary checked by the model

- **Art. 1**: protect and improve the environment ∧ reduce pollutant emissions ∧ promote ecological civilization construction.

## Examples and boundaries

- Holds where all three purposes hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **Justiciability of the purpose clause**: whether Art. 1 can independently serve as an interpretive or adjudicative basis.
2. **"Ecological civilization construction"**: whether its criteria align with ecological environmental protection objectives.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 1 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPurpose`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxPurpose.lean --check-downstream`: 9 candidates (9 valid, 0 invalid), 9/9 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
