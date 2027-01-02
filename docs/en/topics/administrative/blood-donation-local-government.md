# Leadership duties of local people's governments: Blood Donation Law Art. 3

[中文](../../../topics/administrative/blood-donation-local-government.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/BloodDonation/LocalGovernmentLeadership.lean) · [Mapping shard](../../mapping/administrative/blood-donation-local-government.md)

Article 3 of the Blood Donation Law provides that local people's governments at all levels lead blood donation work within their jurisdictions, make unified plans and organise and coordinate relevant departments to do that work together.

## Source and scope

- PRC Blood Donation Law (`cn_04_032`, adopted 1997-12-29, effective 1998-10-01).
- Does not duplicate existing `BloodDonation` modules.
- Not included: specific performance and findings on leading, planning and coordination.

## Boundary checked by the model

- **Art. 3**: leads blood donation work within jurisdiction ∧ makes unified planning ∧ organises and coordinates relevant departments.

## Examples and boundaries

- Holds when all three requirements hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Local people's governments at all levels"**: levels and division of departmental responsibilities.
2. **"Unified planning"**: form and effect of the plan.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 3 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.BloodDonation.LocalGovernmentLeadership`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/LocalGovernmentLeadership.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
