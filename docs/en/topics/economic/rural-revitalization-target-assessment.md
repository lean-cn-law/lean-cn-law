# Target responsibility system and assessment system: Rural Revitalization Promotion Law Art. 68

[中文](../../../topics/economic/rural-revitalization-target-assessment.md) · [Lean model](../../../../CnLaw/Semantics/Economic/RuralRevitalization/TargetAssessment.lean) · [Mapping shard](../../mapping/economic/rural-revitalization-target-assessment.md)

Article 68 provides that the State implements a target responsibility system and an assessment and evaluation system for implementing the rural revitalization strategy, and specifies higher-level government assessment of lower-level governments and use of results.

## Source and scope

- PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01).
- Does not duplicate existing `RuralRevitalization` modules.
- Not included: specific indicators, assessment procedures and the meaning of "objective completion and other matters".

## Boundary checked by the model

- **Art. 68 (system)**: target responsibility system ∧ assessment and evaluation system.
- **Art. 68 (assessment)**: higher-level people's government assesses lower-level government on completion of rural revitalization objectives ∧ assessment results serve as important content of comprehensive assessment of local governments and their responsible persons.

## Examples and boundaries

- System model holds where both systems hold; negated where either is negated; undetermined where either is undetermined.
- Assessment model holds where both requirements hold; negated where either is negated; undetermined where either is undetermined.

## Questions for legal review

1. **"Objective completion and other matters"**: whether matters beyond objective completion are included.
2. **"Important content"**: weight or legal effect of assessment results in comprehensive assessment.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 68 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.TargetAssessment`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/TargetAssessment.lean --check-downstream`: 12 candidates (12 valid, 0 invalid), 12/12 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
