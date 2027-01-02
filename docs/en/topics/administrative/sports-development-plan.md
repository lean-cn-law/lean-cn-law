# Including sports in the national economic and social development plan: Sports Law Art. 3

[中文](../../../topics/administrative/sports-development-plan.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/DevelopmentPlan.lean) · [Mapping](../../mapping/administrative/sports-development-plan.md)

Article 3 of the Sports Law provides: 县级以上人民政府应当将体育事业纳入国民经济和社会发展规划。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of government levels and plan content.

## Boundaries proved by the model

- **Article 3**: people's government at or above county level ∧ include sports cause in national economic and social development plan.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“People's government at or above the county level”**: levels covered.
2. **“Inclusion in the national economic and social development plan”**: interaction with planning documents and budgets.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 3 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.DevelopmentPlan` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.DevelopmentPlan.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
