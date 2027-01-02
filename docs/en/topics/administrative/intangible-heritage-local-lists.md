# Measures for local representative item lists: Intangible Cultural Heritage Law Art. 43

[中文](../../../topics/administrative/intangible-heritage-local-lists.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/IntangibleHeritage/LocalRepresentativeItemLists.lean) · [Mapping shard](../../mapping/administrative/intangible-heritage-local-lists.md)

Article 43 of the Intangible Cultural Heritage Law provides that measures for establishing local representative intangible cultural heritage item lists are formulated by provinces, autonomous regions and municipalities directly under the Central Government with reference to relevant provisions of this Law.

## Source and scope

- PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01).
- Does not duplicate existing `IntangibleHeritage` modules.
- Not included: specific findings on the formulating body and "with reference to relevant provisions".

## Boundary checked by the model

- **Art. 43**: province, autonomous region or municipality formulates measures ∧ with reference to relevant provisions of this Law.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"With reference to relevant provisions of this Law"**: distinction between reference and application.
2. **Formulating body**: provincial government or standing committee.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 43 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.LocalRepresentativeItemLists`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/LocalRepresentativeItemLists.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
