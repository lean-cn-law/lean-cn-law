# Individual and group members, volunteer service and youth work: Red Cross Law Art. 3

[中文](../../../topics/social/red-cross-membership-volunteers.md) · [Lean model](../../../../CnLaw/Semantics/Social/RedCrossSociety/MembershipAndVolunteers.lean) · [Mapping shard](../../mapping/social/red-cross-membership-volunteers.md)

Article 3 of the Red Cross Law provides for individual membership, group membership, State encouragement of volunteer service and support for Red Cross youth work in schools.

## Source and scope

- PRC Red Cross Law (`cn_06_009`, revised 2017-02-24, effective 2017-05-08).
- The four paragraphs are modeled separately without duplication.
- Not included: specific findings; "may voluntarily join" and "may become" are discretionary norms.

## Boundary checked by the model

- **Art. 3(1)**: PRC citizen ∧ recognises the Charter and pays dues ∧ voluntarily joins.
- **Art. 3(2)**: enterprise, public institution or relevant group ∧ applies ∧ becomes group member.
- **Art. 3(3)**: State encourages natural persons, legal persons and other organisations to participate in Red Cross volunteer service.
- **Art. 3(4)**: State supports Red Cross youth work in schools.

## Examples and boundaries

- Paragraphs 1 and 2 are three-requirement conjunctions; paragraphs 3 and 4 have a single requirement.
- Holds when all requirements hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Without distinction as to ethnicity, race, sex, occupation, religious belief or education"**: effect of the non-discrimination principle on membership.
2. **"Group member"**: application and approval procedure.
3. **"Red Cross youth work"**: forms in schools.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 3 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Social.RedCrossSociety.MembershipAndVolunteers`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/MembershipAndVolunteers.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
