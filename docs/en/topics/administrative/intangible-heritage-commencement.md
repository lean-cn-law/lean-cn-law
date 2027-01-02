# Effective date: Intangible Cultural Heritage Law Art. 45

[中文](../../../topics/administrative/intangible-heritage-commencement.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/IntangibleHeritage/Commencement.lean) · [Mapping shard](../../mapping/administrative/intangible-heritage-commencement.md)

Article 45 of the Intangible Cultural Heritage Law provides that this Law takes effect on 1 June 2011.

## Source and scope

- PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01).
- Does not duplicate existing `IntangibleHeritage` modules.
- Not included: specific effects of commencement beyond the date.

## Boundary checked by the model

- **Art. 45**: the effective date is the valid 1 June 2011 ∧ this Law takes effect on that date.

## Examples and boundaries

- Holds for 2011-06-01 with the fact of taking effect; negated for 2011-06-02, 2011-05-31, 2012-06-01 or a negated fact; undetermined when that fact is undetermined.

## Questions for legal review

1. **"Takes effect on 1 June 2011"**: temporal relationship with supporting rules.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 45 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.Commencement`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/Commencement.lean --check-downstream`: 14 candidates (14 valid, 0 invalid), 14/14 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
