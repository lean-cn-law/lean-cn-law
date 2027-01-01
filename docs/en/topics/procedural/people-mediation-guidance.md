# Guidance by judicial administration departments and basic-level courts: People's Mediation Law Art. 5

[中文](../../../topics/procedural/people-mediation-guidance.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/PeopleMediation/Guidance.lean) · [Mapping shard](../../mapping/procedural/people-mediation-guidance.md)

Article 5 of the People's Mediation Law provides that the State Council judicial administration department guides people's mediation work nationwide, county-level and above local judicial administration departments guide local work, and basic-level people's courts give professional guidance on mediation of civil disputes.

## Source and scope

- PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01).
- Does not duplicate existing `PeopleMediation` modules; uses the centralized `mediationFamily`.
- Not included: specific findings on duties of guiding bodies and content of professional guidance.

## Boundary checked by the model

- **Art. 5(1) first sentence**: State Council judicial administration guides national work.
- **Art. 5(1) second sentence**: county-level and above local judicial administration guides local work.
- **Art. 5(2)**: basic-level court gives professional guidance on mediation of civil disputes.

## Examples and boundaries

- Each model has a single requirement: established / negated / undetermined.

## Questions for legal review

1. **"Guidance"**: methods and legal effect.
2. **"Professional guidance"**: relationship with judicial administration guidance.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 5 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.Guidance`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/Guidance.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
