# Publicity and social awareness: Intangible Cultural Heritage Law Art. 8

[中文](../../../topics/administrative/intangible-heritage-publicity-awareness.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/IntangibleHeritage/PublicityAndAwareness.lean) · [Mapping shard](../../mapping/administrative/intangible-heritage-publicity-awareness.md)

Article 8 of the Intangible Cultural Heritage Law requires county-level and above governments to strengthen publicity for intangible cultural heritage protection and raise society-wide awareness of protection.

## Source and scope

- PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01).
- Does not duplicate existing `IntangibleHeritage` modules.
- Not included: specific findings on government level, publicity and society-wide awareness.

## Boundary checked by the model

- **Art. 8**: county-level or above government ∧ strengthens publicity ∧ raises society-wide awareness.

## Examples and boundaries

- Holds when all three requirements hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Publicity"**: forms and scope.
2. **"Raise society-wide awareness"**: evaluation of outcome-based requirements.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 8 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.PublicityAndAwareness`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/PublicityAndAwareness.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
