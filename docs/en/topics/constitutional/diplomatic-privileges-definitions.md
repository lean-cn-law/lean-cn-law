# Definitions: Diplomatic Privileges Regulations Art. 28

[中文](../../../topics/constitutional/diplomatic-privileges-definitions.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/Definitions.lean) · [Mapping shard](../../mapping/constitutional/diplomatic-privileges-definitions.md)

Article 28 of the Regulations defines nine terms: head of mission, embassy personnel, embassy staff, embassy diplomatic personnel, diplomatic agent, embassy administrative and technical personnel, embassy service personnel, private servant, and embassy premises.

## Source and scope

- PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05).
- Does not duplicate existing `DiplomaticPrivileges` modules.
- Not included: specific findings on status, personnel scope and composition of premises.

## Boundary checked by the model

- **Art. 28**: all nine definitions match this Article.

## Examples and boundaries

- Holds when all nine hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Embassy diplomatic personnel" and "diplomatic agent"**: extension of the two concepts.
2. **"Embassy premises"**: scope of head of mission's residence and appurtenant land.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 28 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Definitions`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/Definitions.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
