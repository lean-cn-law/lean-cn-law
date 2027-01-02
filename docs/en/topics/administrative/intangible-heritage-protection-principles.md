# Protection principles and orientation: Intangible Cultural Heritage Law Art. 4

[中文](../../../topics/administrative/intangible-heritage-protection-principles.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/IntangibleHeritage/ProtectionPrinciples.lean) · [Mapping shard](../../mapping/administrative/intangible-heritage-protection-principles.md)

Article 4 of the Intangible Cultural Heritage Law requires protection to emphasise authenticity, integrity and transmissibility and to benefit cultural identity, national unity and ethnic solidarity, and social harmony and sustainable development.

## Source and scope

- PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01).
- Does not duplicate existing `IntangibleHeritage` modules.
- Not included: specific findings on the principles and orientations.

## Boundary checked by the model

- **Art. 4**: emphasises authenticity, integrity and transmissibility ∧ benefits cultural identity ∧ benefits national unity and ethnic solidarity ∧ benefits social harmony and sustainable development.

## Examples and boundaries

- Holds when all four requirements hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Authenticity, integrity and transmissibility"**: content and reconciliation of the three principles.
2. **"Social harmony and sustainable development"**: normative effect of orientation clauses.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 4 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.ProtectionPrinciples`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/ProtectionPrinciples.lean --check-downstream`: 14 candidates (14 valid, 0 invalid), 14/14 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
