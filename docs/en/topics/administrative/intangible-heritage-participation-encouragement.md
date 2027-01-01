# Encouraging and supporting social participation: Intangible Cultural Heritage Law Art. 9

[中文](../../../topics/administrative/intangible-heritage-participation-encouragement.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/IntangibleHeritage/ParticipationEncouragement.lean) · [Mapping shard](../../mapping/administrative/intangible-heritage-participation-encouragement.md)

Article 9 of the Intangible Cultural Heritage Law provides that the State encourages and supports citizens, legal persons and other organisations to participate in intangible cultural heritage protection.

## Source and scope

- PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01).
- Does not duplicate existing `IntangibleHeritage` modules.
- Not included: specific findings on measures and participation.

## Boundary checked by the model

- **Art. 9**: State encourages and supports citizens, legal persons and other organisations to participate in protection work.

## Examples and boundaries

- Single requirement: established / negated / undetermined.

## Questions for legal review

1. **"Encourage and support"**: measures and legal effect.
2. **"Other organisations"**: scope.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 9 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.ParticipationEncouragement`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/ParticipationEncouragement.lean --check-downstream`: 2 candidates (2 valid, 0 invalid), 2/2 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
