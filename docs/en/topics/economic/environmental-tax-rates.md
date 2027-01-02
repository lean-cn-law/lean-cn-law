# Tax items, amounts and local applicable tax amounts: Environmental Protection Tax Law Art. 6

[中文](../../../topics/economic/environmental-tax-rates.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxRates.lean) · [Mapping shard](../../mapping/economic/environmental-tax-rates.md)

Article 6 has two paragraphs covering implementation of tax items and amounts according to the attached table, and the procedure for determining and adjusting local applicable tax amounts for air and water pollutants.

## Source and scope

- PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28).
- Does not duplicate existing `EnvironmentalTaxDischarge` and other modules.
- Not included: specific findings on the tax amount range, consideration factors and filing procedure.

## Boundary checked by the model

- **Art. 6 para. 1**: tax items ∧ tax amounts implemented according to the attached Environmental Protection Tax Items and Amounts Table.
- **Art. 6 para. 2**: provincial government proposal ∧ local environmental carrying capacity considered ∧ pollutant emission status considered ∧ economic, social and ecological development targets considered ∧ within the tax amount range ∧ decision by same-level people's congress standing committee ∧ filing with NPC Standing Committee and State Council.

## Examples and boundaries

- Para. 1 holds where both requirements hold; negated where either is negated; undetermined where either is undetermined.
- Para. 2 holds where all seven requirements hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **Three "comprehensive consideration" factors in para. 2**: whether all must actually be considered and their relative weight.
2. **"Submitted to the same-level people's congress standing committee for decision"**: whether the provincial standing committee may reject or modify the proposed tax amounts.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 6 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxRates`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxRates.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
