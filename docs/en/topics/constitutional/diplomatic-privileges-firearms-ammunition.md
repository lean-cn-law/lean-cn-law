# Entry of self-use firearms and ammunition by embassies and personnel: Diplomatic Privileges Regulations Art. 19

[中文](../../../topics/constitutional/diplomatic-privileges-firearms-ammunition.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/FirearmsAndAmmunition.lean) · [Mapping shard](../../mapping/constitutional/diplomatic-privileges-firearms-ammunition.md)

Article 19 of the Regulations provides that self-use firearms and ammunition carried into the PRC by embassies and embassy personnel require PRC Government approval and must be handled under relevant PRC Government rules.

## Source and scope

- PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05).
- Does not duplicate existing `DiplomaticPrivileges` modules.
- Not included: specific findings on self-use firearms/ammunition, approval and handling under rules.

## Boundary checked by the model

- **Art. 19**: carries self-use firearms/ammunition into PRC ∧ approved by PRC Government ∧ handled per relevant rules.

## Examples and boundaries

- Holds when all three requirements hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Self-use"**: quantity and use.
2. **"Relevant PRC Government rules"**: interface with firearms control regulations.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 19 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FirearmsAndAmmunition`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/FirearmsAndAmmunition.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
