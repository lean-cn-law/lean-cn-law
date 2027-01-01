# Assessment of black soil protection responsibilities: Black Soil Protection Law Art. 26

[中文](../../../topics/ecology/black-soil-accountability-assessment.md) · [Lean model](../../../../CnLaw/Semantics/Ecology/BlackSoil/AccountabilityAssessment.lean) · [Mapping shard](../../mapping/ecology/black-soil-accountability-assessment.md)

Article 26 provides that the State Council assesses the implementation of black soil protection responsibilities by the governments of the four provincial regions and includes black soil protection in cultivated land protection responsibility objectives.

## Source and scope

- PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01).
- Does not duplicate existing `BlackSoil` modules.
- Not included: specific findings on assessment results, responsibility implementation and cultivated land protection responsibility objectives.

## Boundary checked by the model

- **Art. 26**: State Council assesses implementation of black soil protection responsibilities by four provincial governments ∧ includes black soil protection in cultivated land protection responsibility objectives.

## Examples and boundaries

- Holds where both requirements hold; negated where either is negated; undetermined where either is undetermined.

## Questions for legal review

1. **"Assessment"**: indicators, weights, procedure and use of results.
2. **"Cultivated land protection responsibility objectives"**: alignment with assessment measures for provincial governments.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 26 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Ecology.BlackSoil.AccountabilityAssessment`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/AccountabilityAssessment.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
