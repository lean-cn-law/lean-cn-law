# Use of sending-State flag or emblem on embassy premises and head of mission's vehicles: Diplomatic Privileges Regulations Art. 3

[中文](../../../topics/constitutional/diplomatic-privileges-flag-emblem.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/FlagAndEmblemUse.lean) · [Mapping shard](../../mapping/constitutional/diplomatic-privileges-flag-emblem.md)

Article 3 of the Regulations provides that the embassy and its head of mission have the right to use the sending State's national flag or emblem on embassy premises and the vehicles of the head of mission.

## Source and scope

- PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05).
- Does not duplicate existing `DiplomaticPrivileges` modules.
- Not included: specific findings on flag/emblem use, embassy premises and head of mission's vehicles.

## Boundary checked by the model

- **Art. 3**: uses sending-State flag or emblem ∧ on embassy premises and head of mission's vehicles.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Vehicles of the head of mission"**: scope and registration.
2. **"Use of sending-State flag or emblem"**: display forms and limits.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 3 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FlagAndEmblemUse`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/FlagAndEmblemUse.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
