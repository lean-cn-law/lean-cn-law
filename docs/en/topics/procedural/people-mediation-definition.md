# Definition of people's mediation: People's Mediation Law Art. 2

[中文](../../../topics/procedural/people-mediation-definition.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/PeopleMediation/Definition.lean) · [Mapping shard](../../mapping/procedural/people-mediation-definition.md)

Article 2 of the People's Mediation Law defines people's mediation as activities in which people's mediation committees, through persuasion, guidance and other methods, encourage parties voluntarily to reach mediation agreements on the basis of equal consultation and resolve civil disputes.

## Source and scope

- PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01).
- Does not duplicate existing `PeopleMediation` modules; uses the centralized `mediationFamily`.
- Not included: specific findings on committees, methods, voluntary agreement and civil disputes.

## Boundary checked by the model

- **Art. 2**: persuasion/guidance methods ∧ encourage voluntary agreement on equal consultation ∧ resolve civil disputes.

## Examples and boundaries

- Holds when all three requirements hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Persuasion, guidance and other methods"**: scope of methods.
2. **"Basis of equal consultation"**: determination of equal consultation.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 2 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.Definition`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/Definition.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
