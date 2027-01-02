# Exemption from personal and public services and military obligations: Diplomatic Privileges Regulations Art. 17

[中文](../../../topics/constitutional/diplomatic-privileges-service-military-exemption.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/ExemptionFromServicesAndMilitaryObligations.lean) · [Mapping shard](../../mapping/constitutional/diplomatic-privileges-service-military-exemption.md)

Article 17 of the Regulations provides that diplomatic agents are exempt from all personal and public services and military obligations.

## Source and scope

- PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05).
- Does not duplicate existing `DiplomaticPrivileges` modules.
- Not included: specific findings on diplomatic agent status and scope of services and military obligations.

## Boundary checked by the model

- **Art. 17**: diplomatic agents are exempt from all personal and public services and military obligations.

## Examples and boundaries

- Single requirement: established / negated / undetermined.

## Questions for legal review

1. **"All personal and public services"**: types of service and exceptions.
2. **"Military obligations"**: link with military service and civil defence duties.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 17 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.ExemptionFromServicesAndMilitaryObligations`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/ExemptionFromServicesAndMilitaryObligations.lean --check-downstream`: 2 candidates (2 valid, 0 invalid), 2/2 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
