# Legislative purpose: Diplomatic Privileges and Immunities Regulations Art. 1

[中文](../../../topics/constitutional/diplomatic-privileges-purpose.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/Purpose.lean) · [Mapping shard](../../mapping/constitutional/diplomatic-privileges-purpose.md)

Article 1 of the Regulations on Diplomatic Privileges and Immunities provides that the Regulations are enacted to determine the diplomatic privileges and immunities of foreign embassies and embassy personnel in China and to facilitate foreign embassies' effective performance of their functions on behalf of their States.

## Source and scope

- PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05).
- Does not duplicate existing `DiplomaticPrivileges` modules.
- Not included: realisation and specific findings on the two purposes.

## Boundary checked by the model

- **Art. 1**: determines diplomatic privileges and immunities of foreign embassies and personnel ∧ facilitates effective performance of functions.

## Examples and boundaries

- Holds when both purposes hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Embassy personnel"**: scope and link with definition clauses.
2. **"Effective performance of functions"**: role in interpretation.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 1 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Purpose`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/Purpose.lean --check-downstream`: 5 candidates (5 valid, 0 invalid), 5/5 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
