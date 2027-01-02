# Treatment of representatives and personnel of UN and specialized agency meetings: Diplomatic Privileges Regulations Art. 24

[中文](../../../topics/constitutional/diplomatic-privileges-un-personnel.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/UNMeetingsAndPersonnel.lean) · [Mapping shard](../../mapping/constitutional/diplomatic-privileges-un-personnel.md)

Article 24 of the Regulations provides that the treatment of foreign representatives attending UN and specialized agency conferences in China, UN officials and experts temporarily in China, and UN representative offices and personnel in China is governed by international conventions joined by China and agreements with relevant international organisations.

## Source and scope

- PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05).
- Does not duplicate existing `DiplomaticPrivileges` modules.
- Not included: specific findings on UN personnel categories, conventions and agreements.

## Boundary checked by the model

- **Art. 24**: within listed UN personnel categories ∧ treatment per conventions joined by China and agreements with international organisations.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Relevant international conventions"**: list and reservations.
2. **"Agreements with relevant international organisations"**: hierarchy and scope.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 24 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.UNMeetingsAndPersonnel`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/UNMeetingsAndPersonnel.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
