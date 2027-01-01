# Tax exemptions of diplomatic agents and exceptions: Diplomatic Privileges Regulations Art. 16

[中文](../../../topics/constitutional/diplomatic-privileges-agent-tax-exceptions.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/DiplomaticAgentTaxExceptions.lean) · [Mapping shard](../../mapping/constitutional/diplomatic-privileges-agent-tax-exceptions.md)

Article 16 of the Regulations provides that diplomatic agents are exempt from duties and taxes, with four exceptions.

## Source and scope

- PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05).
- Does not duplicate existing `DiplomaticPrivileges` modules.
- Not included: specific findings on diplomatic agent status, nature of each tax and scope of specific services.

## Boundary checked by the model

- **Exemption principle**: diplomatic agents are exempt from duties and taxes.
- **Item (1)**: taxes included in goods or services prices.
- **Item (2)**: estate taxes (movable property in China at death not excluded).
- **Item (3)**: taxes on private income sourced in China.
- **Item (4)**: fees for specific services.

## Examples and boundaries

- Each model has a single requirement: established / negated / undetermined.

## Questions for legal review

1. **"Normally included in goods or services prices"**: definition of indirect taxes.
2. **"Movable property in China is not excluded"**: scope of movable property and succession procedure.
3. **"Private income"**: source determination.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 16 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticAgentTaxExceptions`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/DiplomaticAgentTaxExceptions.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
