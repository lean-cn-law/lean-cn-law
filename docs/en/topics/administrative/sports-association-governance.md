# Governance and self-discipline of single-sport associations: Sports Law Art. 67

[中文](../../../topics/administrative/sports-association-governance.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/AssociationGovernance.lean) · [Mapping](../../mapping/administrative/sports-association-governance.md)

Article 67 of the Sports Law provides: 单项体育协会应当接受体育行政部门的指导和监管，健全内部治理机制，制定行业规则，加强行业自律。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of guidance/supervision, internal governance, industry rules and self-discipline.

## Boundaries proved by the model

- **Article 67**: accept guidance and supervision of sports administrative departments ∧ improve internal governance mechanism ∧ formulate industry rules ∧ strengthen industry self-discipline.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Guidance and supervision”**: boundary between administrative supervision and association autonomy.
2. **“Industry self-discipline”**: effect and discipline of self-regulatory rules.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 67 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.AssociationGovernance` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AssociationGovernance.lean --check-downstream` generated 14 candidates (14 valid, 0 invalid), killed 14/14 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
