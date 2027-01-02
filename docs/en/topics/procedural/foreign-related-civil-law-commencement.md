# Effective date: Foreign-Related Civil Relations Law Art. 52

[中文](../../../topics/procedural/foreign-related-civil-law-commencement.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/ForeignRelated/Commencement.lean) · [Mapping shard](../../mapping/procedural/foreign-related-civil-law-commencement.md)

Article 52 of the Law on the Application of Laws to Foreign-Related Civil Relations provides that this Law takes effect on 1 April 2011.

## Source and scope

- PRC Law on the Application of Laws to Foreign-Related Civil Relations (`cn_03_022`, adopted 2010-10-28, effective 2011-04-01).
- Does not duplicate existing modules.
- Not included: specific effects of commencement beyond the date.

## Boundary checked by the model

- **Art. 52**: the effective date is the valid 1 April 2011 ∧ this Law takes effect on that date.

## Examples and boundaries

- Holds for 2011-04-01 with the fact of taking effect; negated for 2011-04-02, 2011-04-31 (invalid date), 2012-04-01 or a negated fact of taking effect; undetermined when that fact is undetermined.

## Questions for legal review

1. **"Takes effect on 1 April 2011"**: relationship with temporal effect of related judicial interpretations.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 52 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Procedural.ForeignRelated.Commencement`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/ForeignRelated/Commencement.lean --check-downstream`: 14 candidates (14 valid, 0 invalid), 14/14 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
