# Visiting foreign heads of state, heads of government, foreign ministers and equivalent officials: Diplomatic Privileges Regulations Art. 23

[中文](../../../topics/constitutional/diplomatic-privileges-visiting-officials.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/VisitingHighOfficials.lean) · [Mapping shard](../../mapping/constitutional/diplomatic-privileges-visiting-officials.md)

Article 23 of the Regulations provides that visiting foreign heads of State, heads of government, foreign ministers and other officials of equivalent status enjoy the privileges and immunities under these Regulations.

## Source and scope

- PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05).
- Does not duplicate existing `DiplomaticPrivileges` modules.
- Not included: specific findings on status and enjoyment of privileges and immunities.

## Boundary checked by the model

- **Art. 23**: visiting head of State, head of government, foreign minister or equivalent ∧ enjoys privileges and immunities under Regulations.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Other officials of equivalent status"**: scope and identification.
2. **"Privileges and immunities under these Regulations"**: scope of reference and duration.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 23 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.VisitingHighOfficials`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/VisitingHighOfficials.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
