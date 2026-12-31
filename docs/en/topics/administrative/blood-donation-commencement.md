# Effective date: Blood Donation Law Art. 24

[中文](../../../topics/administrative/blood-donation-commencement.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/BloodDonation/Commencement.lean) · [Mapping shard](../../mapping/administrative/blood-donation-commencement.md)

Article 24 of the Blood Donation Law provides that this Law takes effect on 1 October 1998.

## Source and scope

- PRC Blood Donation Law (`cn_04_032`, adopted 1997-12-29, effective 1998-10-01).
- Does not duplicate existing `BloodDonation` modules.
- Not included: specific effects of commencement beyond the date.

## Boundary checked by the model

- **Art. 24**: the effective date is the valid 1 October 1998 ∧ this Law takes effect on that date.

## Examples and boundaries

- Holds for 1998-10-01 with the fact of taking effect; negated for 1998-10-02, 1998-09-30, 1999-10-01 or a negated fact; undetermined when that fact is undetermined.

## Questions for legal review

1. **"Takes effect on 1 October 1998"**: temporal effect of related supporting rules.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 24 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.BloodDonation.Commencement`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/Commencement.lean --check-downstream`: 14 candidates (14 valid, 0 invalid), 14/14 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
