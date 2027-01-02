# Sports item management system: Sports Law Art. 104

[中文](../../../topics/administrative/sports-item-management.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SportsItemManagement.lean) · [Mapping](../../mapping/administrative/sports-item-management.md)

Article 104 of the Sports Law provides: 国家建立体育项目管理制度，新设体育项目由国务院体育行政部门认定。体育项目目录每四年公布一次。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of the management system, recognizing body and publication cycle.

## Boundaries proved by the model

- **Article 104**: State establishes sports item management system ∧ new sports items recognized by State Council sports administrative department ∧ sports item catalogue published once every four years.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Published once every four years”**: starting point and consequences of delay.
2. **“Newly established sports item”**: recognition standards.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 104 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SportsItemManagement` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsItemManagement.lean --check-downstream` generated 12 candidates (12 valid, 0 invalid), killed 12/12 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
