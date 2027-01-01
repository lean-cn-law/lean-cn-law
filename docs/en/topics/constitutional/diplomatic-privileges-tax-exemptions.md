# Tax exemptions for embassy premises and official fees: Diplomatic Privileges Regulations Art. 5

[中文](../../../topics/constitutional/diplomatic-privileges-tax-exemptions.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/TaxExemptions.lean) · [Mapping shard](../../mapping/constitutional/diplomatic-privileges-tax-exemptions.md)

Article 5 of the Regulations provides that embassy premises are exempt from duties and taxes (except fees charged for specific services), and that fees and charges collected by the embassy for official business are exempt.

## Source and scope

- PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05).
- The paragraphs and clauses are modeled separately; the two models of paragraph 1 share its complete quotation.
- Not included: specific findings on premises, specific services, fees/charges and tax types.

## Boundary checked by the model

- **Art. 5(1) exemption principle**: embassy premises are exempt from duties and taxes.
- **Art. 5(1) proviso**: fees for specific services are outside the exemption.
- **Art. 5(2)**: fees and charges collected for official business are exempt.

## Examples and boundaries

- Each model has a single requirement: established / negated / undetermined.

## Questions for legal review

1. **"Specific services"**: scope of services and fees.
2. **"Fees and charges"**: use of revenue and exemption scope.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 5 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.TaxExemptions`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/TaxExemptions.lean --check-downstream`: 4 candidates (4 valid, 0 invalid), 4/4 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
