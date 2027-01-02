# Government purchase of public sports services: Sports Law Art. 80

[中文](../../../topics/administrative/sports-government-purchase-services.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/GovernmentPurchaseServices.lean) · [Mapping](../../mapping/administrative/sports-government-purchase-services.md)

Article 80 of the Sports Law provides: 国家支持通过政府购买服务的方式提供公共体育服务，提高公共体育服务水平。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of government purchase methods and public sports service level.

## Boundaries proved by the model

- **Article 80**: State supports providing public sports services through government purchase ∧ improve public sports service level.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Government purchase of services”**: scope of purchase and performance evaluation.
2. **“Public sports service level”**: measurement indicators.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 80 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.GovernmentPurchaseServices` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.GovernmentPurchaseServices.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
