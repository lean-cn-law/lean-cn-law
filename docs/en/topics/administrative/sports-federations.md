# All-China Sports Federation and local sports federations: Sports Law Art. 62

[中文](../../../topics/administrative/sports-federations.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SportsFederations.lean) · [Mapping](../../mapping/administrative/sports-federations.md)

Article 62 of the Sports Law provides: 中华全国体育总会和地方各级体育总会是团结各类体育组织和体育工作者、体育爱好者的群众性体育组织，应当在发展体育事业中发挥作用。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of organizational nature and role.

## Boundaries proved by the model

- **Article 62**: All-China and local sports federations are mass sports organizations ∧ play a role in developing the sports cause.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Mass sports organizations”**: legal status and registration management.
2. **“Play a role”**: specific duties and relationship with government.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 62 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SportsFederations` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsFederations.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
