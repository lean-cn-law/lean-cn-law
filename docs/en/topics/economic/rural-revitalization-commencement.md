# Commencement: Rural Revitalization Promotion Law Art. 74

[中文](../../../topics/economic/rural-revitalization-commencement.md) · [Lean model](../../../../CnLaw/Semantics/Economic/RuralRevitalization/Commencement.lean) · [Mapping shard](../../mapping/economic/rural-revitalization-commencement.md)

Article 74 provides that the Law takes effect on 1 June 2021.

## Source and scope

- PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01).
- Does not duplicate existing `RuralRevitalization` modules.
- Not included: specific findings on effective date and commencement, and retroactive effect in individual cases.

## Boundary checked by the model

- **Art. 74**: a valid Gregorian date on or after 2021-06-01 is in force; an earlier date is not yet in force; an invalid Gregorian date fails closed as undetermined.

## Examples and boundaries

- 2021-05-31, 2021-04-29 and 2021-01-01 are not yet in force; 2021-06-01, 2021-06-02, 2021-12-31 and 2022-06-01 are in force; 2021-13-01 and 2021-02-29 are invalid dates and undetermined.

## Questions for legal review

1. **"Effective from 1 June 2021"**: whether the date is included.
2. Application during the period between promulgation (2021-04-29) and commencement (2021-06-01).

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 74 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.Commencement`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/Commencement.lean --check-downstream`: 9 candidates (9 valid, 0 invalid), 9/9 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
