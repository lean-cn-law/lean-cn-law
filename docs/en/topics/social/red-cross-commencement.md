# Effective date: Red Cross Law Art. 30

[中文](../../../topics/social/red-cross-commencement.md) · [Lean model](../../../../CnLaw/Semantics/Social/RedCrossSociety/Commencement.lean) · [Mapping shard](../../mapping/social/red-cross-commencement.md)

Article 30 of the Red Cross Law provides that this Law takes effect on 8 May 2017.

## Source and scope

- PRC Red Cross Law (`cn_06_009`, revised 2017-02-24, effective 2017-05-08).
- Does not duplicate existing `RedCrossSociety` modules.
- Not included: specific effects of commencement beyond the date.

## Boundary checked by the model

- **Art. 30**: the effective date is the valid 8 May 2017 ∧ this Law takes effect on that date.

## Examples and boundaries

- Holds for 2017-05-08 with the fact of taking effect; negated for 2017-05-09, 2017-05-07, 2018-05-08 or a negated fact; undetermined when that fact is undetermined.

## Questions for legal review

1. **"Takes effect on 8 May 2017"**: temporal relationship with the pre-amendment law and supporting rules.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 30 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Social.RedCrossSociety.Commencement`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/Commencement.lean --check-downstream`: 15 candidates (15 valid, 0 invalid), 15/15 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
