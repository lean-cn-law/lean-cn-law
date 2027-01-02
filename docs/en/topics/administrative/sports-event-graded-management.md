# Graded and classified management of sports events: Sports Law Art. 50

[中文](../../../topics/administrative/sports-event-graded-management.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SportsEventGradedManagement.lean) · [Mapping](../../mapping/administrative/sports-event-graded-management.md)

Article 50 of the Sports Law provides: 国家对体育赛事活动实行分级分类管理，具体办法由国务院体育行政部门规定。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: content of grading/classification and specific measures.

## Boundaries proved by the model

- **Article 50**: State implements graded and classified management of sports events ∧ State Council sports department prescribes specific measures.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Grading and classification”**: standards for grades and categories.
2. **“Specific measures”**: boundary of delegated legislation.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 50 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SportsEventGradedManagement` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsEventGradedManagement.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
