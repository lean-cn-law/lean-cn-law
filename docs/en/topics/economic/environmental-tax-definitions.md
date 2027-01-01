# Statutory definitions: Environmental Protection Tax Law Art. 25

[中文](../../../topics/economic/environmental-tax-definitions.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxDefinitions.lean) · [Mapping shard](../../mapping/economic/environmental-tax-definitions.md)

Article 25 defines pollution equivalent, pollutant discharge coefficient and material balance, and states that different pollutants with the same pollution equivalent in the same medium have basically equivalent pollution degrees.

## Source and scope

- PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28).
- Does not duplicate existing `EnvironmentalTaxDischarge` and other modules.
- Not included: application and quantification of the definitions in individual cases.

## Boundary checked by the model

- **Art. 25**: pollution equivalent definition ∧ same-equivalent pollutants in same medium basically equivalent ∧ discharge coefficient definition ∧ material balance definition.

## Examples and boundaries

- Holds where all four definitional contents hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **"Different pollutants with the same pollution equivalent in the same medium have basically equivalent pollution degrees"**: explanatory note or normative fiction.
2. **"Normal technical, economic and management conditions"**: criterion for applying discharge coefficients.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 25 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDefinitions`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxDefinitions.lean --check-downstream`: 14 candidates (14 valid, 0 invalid), 14/14 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
