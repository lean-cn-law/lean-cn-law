# Multi-tier capital market and agricultural futures: Rural Revitalization Promotion Law Art. 64

[中文](../../../topics/economic/rural-revitalization-capital-market.md) · [Lean model](../../../../CnLaw/Semantics/Economic/RuralRevitalization/CapitalMarket.lean) · [Mapping shard](../../mapping/economic/rural-revitalization-capital-market.md)

Article 64 requires the State to improve the multi-tier capital market, promote financing for agriculture-related enterprises, and give play to the functions of agricultural futures.

## Source and scope

- PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01).
- Does not duplicate existing `RuralRevitalization` modules.
- Not included: whether each task is performed and interpretation of concepts such as "multi-tier capital market" and "multiple methods".

## Boundary checked by the model

- **Art. 64**: improving the multi-tier capital market ∧ promoting equity financing for agriculture-related enterprises through multiple channels ∧ developing and regulating the bond market ∧ promoting multiple financing methods for agriculture-related enterprises ∧ enriching agricultural product futures varieties ∧ giving play to futures market price discovery and risk diversification functions.

## Examples and boundaries

- Holds where all six tasks hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **"Develop and regulate the bond market"**: whether development and regulation should be split into independent obligations.
2. **"Give play to price discovery and risk diversification functions"**: whether it is a regulatory objective or a justiciable statutory obligation.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 64 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.CapitalMarket`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/CapitalMarket.lean --check-downstream`: 22 candidates (22 valid, 0 invalid), 22/22 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
