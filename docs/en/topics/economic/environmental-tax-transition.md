# Collecting environmental protection tax and ceasing sewage fees: Environmental Protection Tax Law Art. 28

[中文](../../../topics/economic/environmental-tax-transition.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxTransition.lean) · [Mapping shard](../../mapping/economic/environmental-tax-transition.md)

Article 28 provides that from the commencement date, environmental protection tax is collected under this Law and sewage fees are no longer collected.

## Source and scope

- PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28).
- Does not duplicate existing `EnvironmentalTaxDischarge` and other modules.
- Not included: specific findings on the commencement date, collection and cessation.

## Boundary checked by the model

- **Art. 28**: collection of environmental protection tax under this Law from commencement ∧ no longer collecting sewage fees.

## Examples and boundaries

- Holds where both requirements hold; negated where either is negated; undetermined where either is undetermined.

## Questions for legal review

1. **"No longer collecting sewage fees"**: recovery of prior unpaid sewage fees and cross-period transition.
2. **Transition from sewage fees to environmental protection tax**: payment obligations and refunds.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 28 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxTransition`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxTransition.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
