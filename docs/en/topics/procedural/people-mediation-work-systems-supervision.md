# Mediation work systems, listening to public opinion and accepting public supervision: People's Mediation Law Art. 11

[中文](../../../topics/procedural/people-mediation-work-systems-supervision.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/PeopleMediation/WorkSystemsAndSupervision.lean) · [Mapping shard](../../mapping/procedural/people-mediation-work-systems-supervision.md)

Article 11 of the People's Mediation Law requires people's mediation committees to establish and improve mediation work systems, listen to public opinion and accept public supervision.

## Source and scope

- PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01).
- Does not duplicate existing `PeopleMediation` modules; uses the centralized `mediationFamily`.
- Not included: specific findings on work systems, listening and supervision.

## Boundary checked by the model

- **Art. 11**: establish/improve work systems ∧ listen to public opinion ∧ accept public supervision.

## Examples and boundaries

- Holds when all three hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Various mediation work systems"**: content of systems.
2. **"Accept public supervision"**: form and consequences.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 11 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.WorkSystemsAndSupervision`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/WorkSystemsAndSupervision.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
