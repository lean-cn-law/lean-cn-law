# Public education and commendation: Black Soil Protection Law Art. 7

[中文](../../../topics/ecology/black-soil-education-commendation.md) · [Lean model](../../../../CnLaw/Semantics/Ecology/BlackSoil/EducationAndCommendation.lean) · [Mapping shard](../../mapping/ecology/black-soil-education-commendation.md)

Article 7 has two paragraphs covering government publicity and education to raise awareness, and commendation and rewards for units and individuals making outstanding contributions.

## Source and scope

- PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01).
- Does not duplicate existing `BlackSoil` modules.
- Not included: specific findings on publicity/education, awareness, outstanding contributions, commendation and rewards.

## Boundary checked by the model

- **Art. 7 para. 1**: strengthen publicity and education ∧ raise public awareness of black soil protection.
- **Art. 7 para. 2**: where outstanding contributions are made, commendation ∧ reward according to State provisions.

## Examples and boundaries

- Para. 1 holds where both requirements hold; negated where either is negated; undetermined where either is undetermined.
- Para. 2: no outstanding contribution is treated as not triggered and holds; outstanding contribution with both consequences holds; any failed consequence is negated; undetermined facts propagate under strong Kleene semantics.

## Questions for legal review

1. **"Outstanding contributions" in para. 2**: determining authority, criteria and procedure.
2. **"Relevant State provisions"**: basis for establishing and approving commendation and reward programmes.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 7 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Ecology.BlackSoil.EducationAndCommendation`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/EducationAndCommendation.lean --check-downstream`: 16 candidates (16 valid, 0 invalid), 16/16 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
