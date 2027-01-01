# Coordinated urban-rural industry and farmer-linking incentives: Rural Revitalization Promotion Law Art. 56

[中文](../../../topics/economic/rural-revitalization-industry-coordination.md) · [Lean model](../../../../CnLaw/Semantics/Economic/RuralRevitalization/IndustryCoordination.lean) · [Mapping shard](../../mapping/economic/rural-revitalization-industry-coordination.md)

Article 56 requires people's governments at or above the county level to promote coordinated urban-rural industrial development, establish farmer-linking incentive mechanisms, and achieve a diversified rural economy and whole agricultural industry chain development.

## Source and scope

- PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01).
- Does not duplicate existing `RuralRevitalization` modules.
- Not included: specific findings on the three requirements and interpretation of concepts such as "farmer-linking incentive mechanism".

## Boundary checked by the model

- **Art. 56**: coordinated urban-rural industrial development ∧ farmer-linking incentive mechanism on the basis of safeguarding farmers' principal status ∧ diversified rural economy and whole agricultural industry chain development.

## Examples and boundaries

- Holds where all three requirements hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **"On the basis of safeguarding farmers' principal status"**: whether it is an independent precondition of the second obligation.
2. **"Farmer-linking incentive mechanism"**: specific forms and criteria.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 56 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.IndustryCoordination`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/IndustryCoordination.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
