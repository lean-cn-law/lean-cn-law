# Supplementary application for tonnage tax collection: Ship Tonnage Tax Law Art. 20

[中文](../../../topics/economic/tonnage-tax-collection-fallback.md) · [Lean model](../../../../CnLaw/Semantics/Economic/TonnageTax/TaxCollectionFallback.lean) · [Mapping](../../mapping/economic/tonnage-tax-collection-fallback.md)

Article 20 of the Ship Tonnage Tax Law provides: 吨税的征收，本法未作规定的，依照有关税收征收管理的法律、行政法规的规定执行。

## Sources and scope

- The Ship Tonnage Tax Law of the PRC (`cn_05_051`, adopted 2017-12-27, effective 2018-07-01).
- Distinct from the existing `TonnageTax` modules; no duplication.
- Not covered: specific assessment of collection matters, absence of provision and supplementary application.

## Boundaries proved by the model

- **Article 20**: tonnage tax collection ∧ this Law has no provision ∧ laws and administrative regulations on tax collection and administration apply.

## Examples and boundaries

- Three-way conjunction: all necessary conditions established → established; any element explicitly negated → negated; with no element negated, an undetermined element → undetermined.

## Questions for legal review

1. **“This Law has no provision”**: boundary of supplementary application.
2. **“Laws and administrative regulations on tax collection”**: specific scope of norms.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 20 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Economic.TonnageTax.TaxCollectionFallback` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.TonnageTax.TaxCollectionFallback.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
