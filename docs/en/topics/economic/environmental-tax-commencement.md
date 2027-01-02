# Commencement: Environmental Protection Tax Law Art. 29

[中文](../../../topics/economic/environmental-tax-commencement.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxCommencement.lean) · [Mapping shard](../../mapping/economic/environmental-tax-commencement.md)

Article 29 provides that the Law takes effect on 1 January 2018.

## Source and scope

- PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28; original commencement provision retained).
- Does not duplicate existing `EnvironmentalTaxDischarge` and other modules.
- Not included: application to individual cases and transition to the 2025-10-28 amendment.

## Boundary checked by the model

- **Art. 29**: a valid Gregorian date on or after 2018-01-01 is in force; an earlier date is not yet in force; an invalid Gregorian date fails closed as undetermined.

## Examples and boundaries

- 2017-12-31 and 2017-06-01 are not yet in force; 2018-01-01, 2018-01-02, 2018-12-31, 2025-10-27, 2025-10-28 and 2019-01-01 are in force; 2018-13-01 and 2017-02-29 are invalid dates and undetermined.

## Questions for legal review

1. **"Effective from 1 January 2018"**: whether the date is included.
2. **Second amendment effective 2025-10-28**: relationship with the original commencement provision and application to prior matters.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 29 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxCommencement`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxCommencement.lean --check-downstream`: 8 candidates (8 valid, 0 invalid), 8/8 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
