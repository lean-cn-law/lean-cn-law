# State encouragement and support, local funding guarantee and commendation: People's Mediation Law Art. 6

[中文](../../../topics/procedural/people-mediation-state-support-funding.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/PeopleMediation/StateSupportAndFunding.lean) · [Mapping shard](../../mapping/procedural/people-mediation-state-support-funding.md)

Article 6 of the People's Mediation Law provides that the State encourages and supports people's mediation work, county-level and above local governments provide necessary support and guarantee for funding, and commend and reward outstanding committees and mediators under State regulations.

## Source and scope

- PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01).
- Does not duplicate existing `PeopleMediation` modules; uses the centralized `mediationFamily`.
- Not included: specific findings on encouragement, funding support and commendation.

## Boundary checked by the model

- **First sentence**: State encourages and supports people's mediation work.
- **Second sentence first part**: county-level and above local governments support and guarantee funding.
- **Second sentence second part**: commend and reward outstanding committees and mediators per State regulations.

## Examples and boundaries

- Each model has a single requirement: established / negated / undetermined.

## Questions for legal review

1. **"Necessary support and guarantee"**: funding standards and methods.
2. **"Outstanding contributions"**: conditions for commendation.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 6 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.StateSupportAndFunding`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/StateSupportAndFunding.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
