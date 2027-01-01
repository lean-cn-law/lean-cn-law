# Commencement: Patent Law Art. 82

[中文](../../../topics/civil-commercial/patent-commencement.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentCommencement.lean) · [Mapping shard](../../mapping/civil-commercial/patent-commencement.md)

Article 82 provides that the Law takes effect on 1 April 1985.

## Source and scope

- PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01; original commencement provision retained).
- Does not duplicate existing `Patent*` modules.
- Not included: application to individual cases and transition to the 2020 amendment effective 2021-06-01.

## Boundary checked by the model

- **Art. 82**: a valid Gregorian date on or after 1985-04-01 is in force; an earlier date is not yet in force; an invalid Gregorian date fails closed as undetermined.

## Examples and boundaries

- 1985-03-31 and 1984-12-31 are not yet in force; 1985-04-01, 1985-04-02, 1985-12-31, 1990-01-01, 2020-10-17, 2020-10-18 and 2021-06-01 are in force; 1985-13-01 and 1985-02-29 are invalid dates and undetermined.

## Questions for legal review

1. **"Effective from 1 April 1985"**: whether the date is included.
2. **2020-10-17 amendment effective 2021-06-01**: relationship with the original commencement provision and transitional application to older applications.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 82 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentCommencement`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentCommencement.lean --check-downstream`: 9 candidates (9 valid, 0 invalid), 9/9 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
