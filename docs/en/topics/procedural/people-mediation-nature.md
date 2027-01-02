# Mass-organisation nature of people's mediation committees: People's Mediation Law Art. 7

[中文](../../../topics/procedural/people-mediation-nature.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/PeopleMediation/Nature.lean) · [Mapping shard](../../mapping/procedural/people-mediation-nature.md)

Article 7 of the People's Mediation Law provides that people's mediation committees are mass organisations lawfully established to mediate civil disputes.

## Source and scope

- PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01).
- The existing `Organization` module models Art. 7 through organisation category and action vocabulary; this module models the three `FactStatus` elements and completes coverage registration.
- Not included: specific findings on lawful establishment, mediation and mass organisation.

## Boundary checked by the model

- **Art. 7**: lawfully established ∧ mediates civil disputes ∧ mass organisation.

## Examples and boundaries

- Holds when all three hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Lawfully established"**: legal basis and procedure.
2. **"Mass organisation"**: legal nature and registration.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 7 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.Nature`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/Nature.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
