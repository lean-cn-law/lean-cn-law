# Legislative purpose: Intangible Cultural Heritage Law Art. 1

[中文](../../../topics/administrative/intangible-heritage-purpose.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/IntangibleHeritage/Purpose.lean) · [Mapping shard](../../mapping/administrative/intangible-heritage-purpose.md)

Article 1 of the Intangible Cultural Heritage Law provides that the Law is enacted to inherit and carry forward the fine traditional culture of the Chinese nation, promote socialist spiritual civilisation, and strengthen the protection and preservation of intangible cultural heritage.

## Source and scope

- PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01).
- Does not duplicate existing `IntangibleHeritage` modules.
- Not included: realisation and specific findings on the three purposes.

## Boundary checked by the model

- **Art. 1**: inherits and carries forward fine traditional culture ∧ promotes socialist spiritual civilisation ∧ strengthens protection and preservation.

## Examples and boundaries

- Holds when all three purposes hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Intangible cultural heritage"**: scope and relation to the Art. 2 definition.
2. **"Protection, preservation"**: distinction and measures.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 1 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.Purpose`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/Purpose.lean --check-downstream`: 9 candidates (9 valid, 0 invalid), 9/9 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
