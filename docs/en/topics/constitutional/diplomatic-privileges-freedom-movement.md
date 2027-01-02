# Freedom of movement and travel of embassy personnel: Diplomatic Privileges Regulations Art. 7

[中文](../../../topics/constitutional/diplomatic-privileges-freedom-movement.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/FreedomOfMovement.lean) · [Mapping shard](../../mapping/constitutional/diplomatic-privileges-freedom-movement.md)

Article 7 of the Regulations provides that embassy personnel enjoy freedom of movement and travel within the territory of the PRC, except for areas whose entry is prohibited or restricted by the PRC Government.

## Source and scope

- PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05).
- Does not duplicate existing `DiplomaticPrivileges` modules.
- Not included: specific findings on embassy personnel, movement/travel and restricted areas.

## Boundary checked by the model

- **Art. 7**: embassy personnel have freedom of movement and travel ∧ not within areas prohibited or restricted by the PRC Government.

## Examples and boundaries

- Holds where freedom holds and the person is not in a restricted area; negated where freedom fails or the person is in a restricted area; undetermined where freedom holds and restricted-area status is undetermined.

## Questions for legal review

1. **"Areas whose entry is prohibited or restricted"**: scope and form of designation.
2. **"Freedom of movement and travel"**: whether it includes residence and change thereof.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 7 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FreedomOfMovement`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/FreedomOfMovement.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
