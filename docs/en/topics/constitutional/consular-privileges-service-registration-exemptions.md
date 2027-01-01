# Exemption from services and military obligations, and from foreigner registration and residence permit obligations: Consular Privileges Regulations Art. 18

[中文](../../../topics/constitutional/consular-privileges-service-registration-exemptions.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/ServiceAndRegistrationExemptions.lean) · [Mapping shard](../../mapping/constitutional/consular-privileges-service-registration-exemptions.md)

Article 18 of the Regulations provides that consular members are exempt from all personal and public services and military obligations, and that consular officers and consular administrative and technical staff are exempt from PRC foreigner registration and residence permit obligations.

## Source and scope

- PRC Regulations on Consular Privileges and Immunities (`cn_02_019`, adopted and effective 1990-10-30).
- The paragraphs are modeled separately without duplication.
- Not included: specific findings on personnel scope, services/military and registration/residence permit obligations.

## Boundary checked by the model

- **Art. 18(1)**: consular members exempt from all personal and public services and military obligations.
- **Art. 18(2)**: consular officers and administrative/technical staff exempt from foreigner registration and residence permit obligations.

## Examples and boundaries

- Each model has a single requirement: established / negated / undetermined.

## Questions for legal review

1. **"All personal and public services"**: types and exceptions.
2. **"Foreigner registration and residence permit"**: interface with exit-entry administration regulations.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 18 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.ServiceAndRegistrationExemptions`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/ServiceAndRegistrationExemptions.lean --check-downstream`: 4 candidates (4 valid, 0 invalid), 4/4 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
