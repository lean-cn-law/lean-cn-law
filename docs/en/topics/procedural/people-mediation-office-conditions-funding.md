# Office conditions and work funding provided by villagers'/residents' committees and enterprises/institutions: People's Mediation Law Art. 12

[中文](../../../topics/procedural/people-mediation-office-conditions-funding.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/PeopleMediation/OfficeConditionsAndFunding.lean) · [Mapping shard](../../mapping/procedural/people-mediation-office-conditions-funding.md)

Article 12 of the People's Mediation Law requires villagers' committees, residents' committees and enterprises and institutions to provide office conditions and necessary work funding for people's mediation committees.

## Source and scope

- PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01).
- Does not duplicate existing `PeopleMediation` modules; uses the centralized `mediationFamily`.
- Not included: specific findings on providers, office conditions and funding.

## Boundary checked by the model

- **Art. 12**: provide office conditions ∧ provide necessary work funding.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Necessary work funding"**: funding standard.
2. **"Enterprises and institutions"**: scope of coverage.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 12 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.OfficeConditionsAndFunding`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/OfficeConditionsAndFunding.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
