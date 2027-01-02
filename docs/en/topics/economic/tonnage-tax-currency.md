# Tonnage tax, late payment surcharges and fines calculated in RMB: Ship Tonnage Tax Law Art. 19

[中文](../../../topics/economic/tonnage-tax-currency.md) · [Lean model](../../../../CnLaw/Semantics/Economic/TonnageTax/CurrencyDenomination.lean) · [Mapping](../../mapping/economic/tonnage-tax-currency.md)

Article 19 of the Ship Tonnage Tax Law provides: 吨税税款、税款滞纳金、罚款以人民币计算。

## Sources and scope

- The Ship Tonnage Tax Law of the PRC (`cn_05_051`, adopted 2017-12-27, effective 2018-07-01).
- Distinct from the existing `TonnageTax` modules; no duplication.
- Not covered: specific assessment of amounts and denominations.

## Boundaries proved by the model

- **Article 19**: tonnage tax calculated in RMB ∧ tax late payment surcharge calculated in RMB ∧ fine calculated in RMB.

## Examples and boundaries

- Three-way conjunction: all necessary conditions established → established; any element explicitly negated → negated; with no element negated, an undetermined element → undetermined.

## Questions for legal review

1. **“Calculated in RMB”**: foreign currency conversion rules.
2. **“Fine”**: range and procedure of fines.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 19 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Economic.TonnageTax.CurrencyDenomination` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.TonnageTax.CurrencyDenomination.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
