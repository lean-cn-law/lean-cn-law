# Autonomous sports organizations: Sports Law Art. 68

[中文](../../../topics/administrative/sports-autonomous-organizations.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/AutonomousSportsOrganizations.lean) · [Mapping](../../mapping/administrative/sports-autonomous-organizations.md)

Article 68 of the Sports Law provides: 国家鼓励发展青少年体育俱乐部、社区健身组织等各类自治性体育组织。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of each type of autonomous sports organization.

## Boundaries proved by the model

- **Article 68**: encourage youth sports clubs ∧ encourage community fitness organizations ∧ encourage other autonomous sports organizations of various types.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Autonomous sports organizations”**: registration and legal status.
2. **“And other types”**: scope of the open list.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 68 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.AutonomousSportsOrganizations` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AutonomousSportsOrganizations.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
