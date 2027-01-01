# Encouraging inheritance and dissemination of representative items: Intangible Cultural Heritage Law Art. 28

[中文](../../../topics/administrative/intangible-heritage-representative-items-encouragement.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/IntangibleHeritage/RepresentativeItemsEncouragement.lean) · [Mapping shard](../../mapping/administrative/intangible-heritage-representative-items-encouragement.md)

Article 28 of the Intangible Cultural Heritage Law provides that the State encourages and supports inheritance and dissemination of representative intangible cultural heritage items.

## Source and scope

- PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01).
- Does not duplicate existing `IntangibleHeritage` modules.
- Not included: specific findings on measures and inheritance/dissemination.

## Boundary checked by the model

- **Art. 28**: State encourages and supports inheritance and dissemination of representative items.

## Examples and boundaries

- Single requirement: established / negated / undetermined.

## Questions for legal review

1. **"Representative items"**: listing system and recognition.
2. **"Inheritance and dissemination"**: distinction and measures.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 28 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.RepresentativeItemsEncouragement`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/RepresentativeItemsEncouragement.lean --check-downstream`: 2 candidates (2 valid, 0 invalid), 2/2 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
