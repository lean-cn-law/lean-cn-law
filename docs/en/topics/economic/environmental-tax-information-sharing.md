# Tax-related information sharing and work cooperation: Environmental Protection Tax Law Art. 15

[中文](../../../topics/economic/environmental-tax-information-sharing.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxInformationSharing.lean) · [Mapping shard](../../mapping/economic/environmental-tax-information-sharing.md)

Article 15 has three paragraphs covering the information sharing platform and work cooperation mechanism, ecology-to-tax information transfers, and tax-to-ecology information transfers.

## Source and scope

- PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28).
- Does not duplicate existing `EnvironmentalTaxDischarge` and other modules.
- Not included: findings on the sharing platform, cooperation mechanism, information scope and frequency of "regular" transfer.

## Boundary checked by the model

- **Art. 15 para. 1**: establish tax-related information sharing platform ∧ establish work cooperation mechanism.
- **Art. 15 para. 2**: discharge permits ∧ emission data ∧ environmental violation information ∧ administrative punishment information all regularly transferred to tax authorities.
- **Art. 15 para. 3**: tax declarations ∧ tax remittance ∧ reductions/exemptions ∧ unpaid tax ∧ risk points all regularly transferred to ecology and environment departments.

## Examples and boundaries

- Each paragraph holds where all listed information is regularly transferred; negated where any category is not transferred; undetermined where any is undetermined.

## Questions for legal review

1. **"Regularly"**: whether frequency is set by departmental rules or local regulations.
2. **Information sharing and protection of personal information/trade secrets**: alignment with the Data Security Law.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 15 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxInformationSharing`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxInformationSharing.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
