# Tax exemptions of consular officers and administrative/technical staff, exceptions and service staff wages: Consular Privileges Regulations Art. 17

[中文](../../../topics/constitutional/consular-privileges-tax-exceptions.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/TaxExemptionsAndExceptions.lean) · [Mapping shard](../../mapping/constitutional/consular-privileges-tax-exceptions.md)

Article 17 of the Regulations provides that consular officers and consular administrative and technical staff are exempt from duties and taxes with five exceptions, and that wages of consular service staff for services are exempt.

## Source and scope

- PRC Regulations on Consular Privileges and Immunities (`cn_02_019`, adopted and effective 1990-10-30).
- Does not duplicate existing `ConsularPrivileges` modules.
- Not included: specific findings on personnel categories, nature of taxes, specific services and wages.

## Boundary checked by the model

- **Exemption principle**: consular officers and administrative/technical staff are exempt from duties and taxes.
- **Items (1)–(5)**: goods/services price taxes; private immovable property taxes (except consular premises); estate taxes (movable property at consular officer's death exempt); private income sourced in China; fees for specific services.
- **Paragraph 2**: wages of consular service staff for services are exempt.

## Examples and boundaries

- Each model has a single requirement: established / negated / undetermined.

## Questions for legal review

1. **"Private immovable property in China"**: boundary with property used as consular premises.
2. **"Movable property in China at consular officer's death"**: succession and exemption procedure.
3. **"Wages"**: source and scope of exemption.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 17 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.TaxExemptionsAndExceptions`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/TaxExemptionsAndExceptions.lean --check-downstream`: 4 candidates (4 valid, 0 invalid), 4/4 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
