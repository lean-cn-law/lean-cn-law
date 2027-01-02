# Rewards for outstanding blood donation units and individuals: Blood Donation Law Art. 17

[中文](../../../topics/administrative/blood-donation-rewards.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/BloodDonation/RewardsForDonation.lean) · [Mapping shard](../../mapping/administrative/blood-donation-rewards.md)

Article 17 of the Blood Donation Law provides that people's governments at all levels and Red Cross societies give rewards to units and individuals who actively participate in blood donation or achieve outstanding results in blood donation work.

## Source and scope

- PRC Blood Donation Law (`cn_04_032`, adopted 1997-12-29, effective 1998-10-01).
- Does not duplicate existing `BloodDonation` modules.
- Not included: specific findings on eligibility, outstanding results and rewarding bodies.

## Boundary checked by the model

- **Art. 17**: qualifying units and individuals ∧ governments at all levels and Red Cross give rewards.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Actively participate" and "outstanding results"**: evaluation criteria.
2. **"Give rewards"**: forms and procedure.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 17 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.BloodDonation.RewardsForDonation`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/RewardsForDonation.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
