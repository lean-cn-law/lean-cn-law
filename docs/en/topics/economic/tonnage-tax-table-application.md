# Tonnage tax items and rates applied per attached table: Ship Tonnage Tax Law Art. 2

[中文](../../../topics/economic/tonnage-tax-table-application.md) · [Lean model](../../../../CnLaw/Semantics/Economic/TonnageTax/TaxTableApplication.lean) · [Mapping](../../mapping/economic/tonnage-tax-table-application.md)

Article 2 of the Ship Tonnage Tax Law provides: 吨税的税目、税率依照本法所附的《吨税税目税率表》执行。

## Sources and scope

- The Ship Tonnage Tax Law of the PRC (`cn_05_051`, adopted 2017-12-27, effective 2018-07-01).
- Distinct from the existing `TonnageTax` modules; no duplication.
- Not covered: specific assessment of the table's content and application.

## Boundaries proved by the model

- **Article 2**: tonnage tax items ∧ rates ∧ applied in accordance with the attached Ship Tonnage Tax Item and Rate Table.

## Examples and boundaries

- Three-way conjunction: all necessary conditions established → established; any element explicitly negated → negated; with no element negated, an undetermined element → undetermined.

## Questions for legal review

1. **“Item and rate table”**: whether amending the schedule requires amending the Law.
2. **“Tax items”**: net tonnage grading standards.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 2 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Economic.TonnageTax.TaxTableApplication` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.TonnageTax.TaxTableApplication.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
