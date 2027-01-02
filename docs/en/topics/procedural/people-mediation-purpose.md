# Purpose: People's Mediation Law Art. 1

[中文](../../../topics/procedural/people-mediation-purpose.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/PeopleMediation/Purpose.lean) · [Mapping shard](../../mapping/procedural/people-mediation-purpose.md)

Article 1 of the People's Mediation Law states the purposes of improving the people's mediation system, standardising people's mediation activities, timely resolving civil disputes and maintaining social harmony and stability.

## Source and scope

- PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01).
- Does not duplicate existing `PeopleMediation` modules.
- Not included: specific findings on the four purposes.

## Boundary checked by the model

- **Art. 1**: improve system ∧ standardise activities ∧ resolve disputes timely ∧ maintain stability.

## Examples and boundaries

- Holds when all four hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Timely"**: standard of timeliness.
2. **"Social harmony and stability"**: evaluation standard.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 1 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.Purpose`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/Purpose.lean --check-downstream`: 13 candidates (13 valid, 0 invalid), 13/13 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
