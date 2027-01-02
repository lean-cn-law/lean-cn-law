# Definition and Cultural Relics Protection Law interface: Intangible Cultural Heritage Law Art. 2

[中文](../../../topics/administrative/intangible-heritage-definition.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/IntangibleHeritage/Definition.lean) · [Mapping shard](../../mapping/administrative/intangible-heritage-definition.md)

Article 2 of the Intangible Cultural Heritage Law defines intangible cultural heritage, lists six categories of expression and related objects and places, and provides that component objects and places that are cultural relics are governed by the Cultural Relics Protection Law.

## Source and scope

- PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01).
- The paragraphs are modeled separately; paragraph 1 quotation includes the full list.
- Not included: specific findings on the definition elements.

## Boundary checked by the model

- **Art. 2(1)**: passed down through generations ∧ regarded as part of cultural heritage ∧ traditional expression or related object/place ∧ within enumerated categories.
- **Art. 2(2)**: object/place component of intangible heritage ∧ belongs to cultural relics ∧ Cultural Relics Protection Law applies.

## Examples and boundaries

- Each paragraph holds when all its conjunctive requirements hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Regarded as part of its cultural heritage"**: community recognition versus subjective test.
2. **Item (6) residual category**: scope of "other intangible cultural heritage".
3. **Paragraph 2 interface**: law application where cultural relics and intangible heritage overlap.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 2 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.Definition`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/Definition.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
