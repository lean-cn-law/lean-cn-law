# Commencement: Diplomatic Privileges Regulations Art. 29

[中文](../../../topics/constitutional/diplomatic-privileges-commencement.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/Commencement.lean) · [Mapping shard](../../mapping/constitutional/diplomatic-privileges-commencement.md)

Article 29 of the Regulations provides that the Regulations take effect on the date of promulgation.

## Source and scope

- PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05).
- Does not duplicate existing `DiplomaticPrivileges` modules.
- Not included: specific findings on promulgation date and taking effect.

## Boundary checked by the model

- **Art. 29**: effective date is promulgation date (1986-09-05) ∧ takes effect on promulgation date.

## Examples and boundaries

- Holds where date is 1986-09-05 and taking-effect fact holds; negated where date differs or fact negated; invalid dates fail closed.

## Questions for legal review

1. **"Date of promulgation"**: publication vehicle and time of effect.
2. **Taking-effect fact**: whether promulgation and commencement dates coincide.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 29 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Commencement`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/Commencement.lean --check-downstream`: 15 candidates (15 valid, 0 invalid), 15/15 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
