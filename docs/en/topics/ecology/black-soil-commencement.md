# Commencement: Black Soil Protection Law Art. 38

[中文](../../../topics/ecology/black-soil-commencement.md) · [Lean model](../../../../CnLaw/Semantics/Ecology/BlackSoil/Commencement.lean) · [Mapping shard](../../mapping/ecology/black-soil-commencement.md)

Article 38 provides that the Law takes effect on 1 August 2022.

## Source and scope

- PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01).
- Does not duplicate existing `BlackSoil` modules.
- Not included: specific findings on effective date and commencement in individual cases.

## Boundary checked by the model

- **Art. 38**: a valid Gregorian date on or after 2022-08-01 is in force; an earlier date is not yet in force; an invalid Gregorian date fails closed as undetermined.

## Examples and boundaries

- 2022-07-31 and 2022-06-24 are not yet in force; 2022-08-01, 2022-08-02, 2022-12-31 and 2023-08-01 are in force; 2022-13-01 and 2022-02-29 are invalid dates and undetermined.

## Questions for legal review

1. **"Effective from 1 August 2022"**: whether the date is included.
2. Application during the period between promulgation (2022-06-24) and commencement (2022-08-01).

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 38 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Ecology.BlackSoil.Commencement`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/Commencement.lean --check-downstream`: 9 candidates (9 valid, 0 invalid), 9/9 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
