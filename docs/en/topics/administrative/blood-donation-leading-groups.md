# Encouraging leading groups to donate first: Blood Donation Law Art. 7

[中文](../../../topics/administrative/blood-donation-leading-groups.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/BloodDonation/LeadingGroups.lean) · [Mapping shard](../../mapping/administrative/blood-donation-leading-groups.md)

Article 7 of the Blood Donation Law provides that the State encourages State functionaries, active-duty servicemen and college students to take the lead in blood donation and set an example for a new social trend.

## Source and scope

- PRC Blood Donation Law (`cn_04_032`, adopted 1997-12-29, effective 1998-10-01).
- Does not duplicate existing `BloodDonation` modules.
- Not included: specific findings on encouragement measures, status of the three groups and exemplary effect.

## Boundary checked by the model

- **Art. 7**: the State encourages State functionaries, active-duty servicemen and college students to donate first ∧ set an example for a new social trend.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Lead in blood donation"**: implementation of an encouraging norm.
2. **"College students"**: scope.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 7 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.BloodDonation.LeadingGroups`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/LeadingGroups.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
