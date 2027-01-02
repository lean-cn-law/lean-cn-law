# Blood station nature, establishment approval and conditions: Blood Donation Law Art. 8

[中文](../../../topics/administrative/blood-donation-station-establishment.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/BloodDonation/BloodStationEstablishmentAndConditions.lean) · [Mapping shard](../../mapping/administrative/blood-donation-station-establishment.md)

Article 8 of the Blood Donation Law provides that blood stations are non-profit public welfare institutions collecting and providing clinical blood use, that establishing a blood station to collect blood from citizens requires approval of the State Council or provincial health department, that stations provide safe, hygienic and convenient conditions, and that the State Council health department formulates establishment conditions and management measures.

## Source and scope

- PRC Blood Donation Law (`cn_04_032`, adopted 1997-12-29, effective 1998-10-01).
- The sentences are modeled separately and share the complete quotation of Art. 8.
- Not included: specific findings on station nature, approving authority, conditions and formulation.

## Boundary checked by the model

- **Art. 8 first sentence**: institution collecting and providing clinical blood use ∧ non-profit public welfare organisation.
- **Art. 8 second sentence**: establishes blood station to collect blood ∧ approved by State Council or provincial health department.
- **Art. 8 third sentence**: provides safe, hygienic and convenient conditions for donors.
- **Art. 8 fourth sentence**: State Council health department formulates station conditions and management measures.

## Examples and boundaries

- Sentences 1 and 2 are two-requirement conjunctions; sentences 3 and 4 have a single requirement.
- Holds when all requirements hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Non-profit public welfare organisation"**: legal person status of blood stations.
2. **"Provincial health department"**: division of approval authority.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 8 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.BloodDonation.BloodStationEstablishmentAndConditions`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/BloodStationEstablishmentAndConditions.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
