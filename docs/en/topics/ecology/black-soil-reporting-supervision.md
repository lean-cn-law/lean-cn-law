# Reporting to the people's congress or its standing committee and accepting supervision: Black Soil Protection Law Art. 28

[中文](../../../topics/ecology/black-soil-reporting-supervision.md) · [Lean model](../../../../CnLaw/Semantics/Ecology/BlackSoil/ReportingAndSupervision.lean) · [Mapping shard](../../mapping/ecology/black-soil-reporting-supervision.md)

Article 28 requires people's governments at or above county level to report black soil protection to the people's congress at the same level or its standing committee and accept supervision according to law.

## Source and scope

- PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01).
- Does not duplicate existing `BlackSoil` modules.
- Not included: specific findings on report content/form and supervision procedure.

## Boundary checked by the model

- **Art. 28**: report black soil protection to same-level people's congress or its standing committee ∧ accept supervision according to law.

## Examples and boundaries

- Holds where both requirements hold; negated where either is negated; undetermined where either is undetermined.

## Questions for legal review

1. **"People's congress or its standing committee at the same level"**: basis for choosing plenary session or standing committee.
2. **"Accept supervision according to law"**: supervision forms (reports, inquiries, questioning, law enforcement inspections) and alignment with the Supervision Law.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 28 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Ecology.BlackSoil.ReportingAndSupervision`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/ReportingAndSupervision.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
