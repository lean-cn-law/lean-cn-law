# No fees charged for mediating civil disputes: People's Mediation Law Art. 4

[中文](../../../topics/procedural/people-mediation-no-fees.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/PeopleMediation/NoFees.lean) · [Mapping shard](../../mapping/procedural/people-mediation-no-fees.md)

Article 4 of the People's Mediation Law provides that people's mediation committees shall not charge any fees for mediating civil disputes.

## Source and scope

- PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01).
- Does not duplicate existing `PeopleMediation` modules; uses the centralized `mediationFamily`.
- Not included: specific findings on committees, civil disputes and fees.

## Boundary checked by the model

- **Art. 4**: committees charge no fees for mediating civil disputes.

## Examples and boundaries

- Single requirement: established / negated / undetermined.

## Questions for legal review

1. **"No fees"**: whether third-party or disguised fees are included.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 4 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.NoFees`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/NoFees.lean --check-downstream`: 2 candidates (2 valid, 0 invalid), 2/2 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
