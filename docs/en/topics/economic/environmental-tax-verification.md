# Tax authority verification under approved calculation: Environmental Protection Tax Law Art. 21

[中文](../../../topics/economic/environmental-tax-verification.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxVerification.lean) · [Mapping shard](../../mapping/economic/environmental-tax-verification.md)

Article 21 provides that where pollutant emission amounts are approved and calculated under Article 10 paragraph 4, the tax authority together with the ecology and environment department verifies types, quantities and payable tax amount.

## Source and scope

- PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28).
- Does not duplicate existing `EnvironmentalTaxDischarge` and other modules.
- Not included: applicability of Art. 10 para. 4 and specific verification findings.

## Boundary checked by the model

- **Art. 21**: where calculation under Art. 10 para. 4 holds, verification of pollutant emission types ∧ quantities ∧ payable tax amount by the tax authority together with the ecology and environment department.

## Examples and boundaries

- An unestablished condition is treated as not triggered and holds; an established condition with all three verification consequences holds; an established condition with any failed consequence is negated; undetermined facts propagate under strong Kleene semantics.

## Questions for legal review

1. **"Together with"**: the principal-subordinate relationship and disagreement resolution between tax authority and ecology department.
2. **Link between approved calculation and taxpayer self-declaration**: whether taxpayers may separately declare or seek review after verification.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 21 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxVerification`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxVerification.lean --check-downstream`: 14 candidates (14 valid, 0 invalid), 14/14 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
