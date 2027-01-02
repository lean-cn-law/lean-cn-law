# Establishment and use of exhibition and inheritance venues: Intangible Cultural Heritage Law Art. 36

[中文](../../../topics/administrative/intangible-heritage-exhibition-venues.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/IntangibleHeritage/ExhibitionAndInheritanceVenues.lean) · [Mapping shard](../../mapping/administrative/intangible-heritage-exhibition-venues.md)

Article 36 of the Intangible Cultural Heritage Law provides that the State encourages and supports citizens, legal persons and other organisations to lawfully establish exhibition and inheritance venues to display and transmit representative intangible cultural heritage items.

## Source and scope

- PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01).
- Does not duplicate existing `IntangibleHeritage` modules.
- Not included: specific findings on venue establishment, encouragement/support and display/inheritance conduct.

## Boundary checked by the model

- **Art. 36**: encourages and supports lawful establishment of exhibition and inheritance venues ∧ display and inheritance of representative items.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Exhibition venues and inheritance venues"**: scope and functional distinction.
2. **"Lawful establishment"**: procedure and market access.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 36 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.ExhibitionAndInheritanceVenues`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/ExhibitionAndInheritanceVenues.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
