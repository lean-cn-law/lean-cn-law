# Mediation methods, hearing statements, explanation/guidance and proposing solutions: People's Mediation Law Art. 22

[中文](../../../topics/procedural/people-mediation-methods-guidance.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/PeopleMediation/MediationMethodsAndGuidance.lean) · [Mapping shard](../../mapping/procedural/people-mediation-methods-guidance.md)

Article 22 of the People's Mediation Law requires mediators to adopt multiple methods, hear statements, explain laws/regulations/policies, patiently guide, propose solutions and help parties voluntarily reach mediation agreements.

## Source and scope

- PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01).
- Does not duplicate existing `PeopleMediation` modules; uses the centralized `mediationFamily`.
- Not included: specific findings on methods, hearing, explanation and solutions.

## Boundary checked by the model

- **Art. 22**: multiple methods ∧ fully hear statements ∧ explain policies/laws ∧ patient guidance ∧ propose solution on equal consultation/mutual accommodation ∧ help voluntary agreement.

## Examples and boundaries

- Holds when all six hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Multiple methods"**: scope and discretion of methods.
2. **"Fully hear"**: standard of fullness.
3. **"Mutual accommodation"**: test.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 22 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.MediationMethodsAndGuidance`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/MediationMethodsAndGuidance.lean --check-downstream`: 22 candidates (22 valid, 0 invalid), 22/22 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
