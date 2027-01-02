# Duties of persons enjoying consular privileges and immunities: Consular Privileges Regulations Art. 24

[中文](../../../topics/constitutional/consular-privileges-duties.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/DutiesOfPersonsEnjoyingPrivileges.lean) · [Mapping shard](../../mapping/constitutional/consular-privileges-duties.md)

Article 24 of the Regulations provides that persons enjoying consular privileges and immunities shall respect PRC laws and regulations, shall not interfere in PRC internal affairs, and shall not use premises or residences for purposes inconsistent with consular functions.

## Source and scope

- PRC Regulations on Consular Privileges and Immunities (`cn_02_019`, adopted and effective 1990-10-30).
- Does not duplicate existing `ConsularPrivileges` modules.
- Not included: specific findings on respect for laws, non-interference and inconsistent use.

## Boundary checked by the model

- **Art. 24**: respect PRC laws and regulations ∧ no interference in internal affairs ∧ no use of premises/residences for inconsistent purposes.

## Examples and boundaries

- Holds when all three duties hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Respect PRC laws and regulations"**: nature of duty and consequences.
2. **"Purposes inconsistent with consular functions"**: test.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 24 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.DutiesOfPersonsEnjoyingPrivileges`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/DutiesOfPersonsEnjoyingPrivileges.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
