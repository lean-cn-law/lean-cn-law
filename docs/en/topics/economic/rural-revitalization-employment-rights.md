# Encouraging urban employment and equal employment protection: Rural Revitalization Promotion Law Art. 57

[中文](../../../topics/economic/rural-revitalization-employment-rights.md) · [Lean model](../../../../CnLaw/Semantics/Economic/RuralRevitalization/EmploymentRights.lean) · [Mapping shard](../../mapping/economic/rural-revitalization-employment-rights.md)

Article 57 requires people's governments at all levels and their relevant departments to encourage farmers to work in cities, implement equal employment and equal pay for equal work, and safeguard migrant workers' wage payment and social security rights.

## Source and scope

- PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01).
- Does not duplicate existing `RuralRevitalization` modules.
- Not included: specific findings on the four requirements and interpretation of concepts such as "safeguard according to law".

## Boundary checked by the model

- **Art. 57**: encouraging farmers' urban employment ∧ full implementation of equal employment and equal pay ∧ lawful safeguard of wage payment ∧ lawful safeguard of social security rights.

## Examples and boundaries

- Holds where all four requirements hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **"Equal pay for equal work"**: whether it includes benefits and the calculation basis.
2. **"Lawful safeguard of migrant workers' wage payment and social security rights"**: whether the two are separate requirements.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 57 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.EmploymentRights`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/EmploymentRights.lean --check-downstream`: 14 candidates (14 valid, 0 invalid), 14/14 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
