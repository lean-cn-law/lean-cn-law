# Establishment of people's mediation committees by reference by townships, subdistricts, social organisations or other organisations: People's Mediation Law Art. 34

[中文](../../../topics/procedural/people-mediation-establishment-by-reference.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/PeopleMediation/EstablishmentByReference.lean) · [Mapping shard](../../mapping/procedural/people-mediation-establishment-by-reference.md)

Article 34 of the People's Mediation Law provides that townships, subdistricts, social organisations or other organisations may, as needed, establish people's mediation committees with reference to relevant provisions of the Law to mediate civil disputes.

## Source and scope

- PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01).
- Does not duplicate existing `PeopleMediation` modules; uses the centralized `mediationFamily`.
- Not included: specific findings on establishing bodies, need, reference establishment and mediation; "may" is permissive.

## Boundary checked by the model

- **Art. 34**: as needed establish committee with reference to Law ∧ mediate civil disputes.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"As needed"**: determination of need.
2. **"With reference to relevant provisions"**: scope of reference vs direct application.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 34 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.EstablishmentByReference`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/EstablishmentByReference.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
