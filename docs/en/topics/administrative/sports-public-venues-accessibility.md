# Planning, procedures and accessibility of public sports venues and facilities: Sports Law Art. 82

[中文](../../../topics/administrative/sports-public-venues-accessibility.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/PublicVenuesPlanningAccessibility.lean) · [Mapping](../../mapping/administrative/sports-public-venues-accessibility.md)

Article 82 of the Sports Law provides: 县级以上地方人民政府应当将本行政区域内公共体育场地设施的建设纳入国民经济和社会发展规划、国土空间规划，未经法定程序不得变更。公共体育场地设施的规划设计和竣工验收，应当征求本级人民政府体育行政部门意见。公共体育场地设施的设计和建设，应当符合国家无障碍环境建设要求，有效满足老年人、残疾人等特定群体的无障碍需求。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of planning inclusion, procedure opinions and accessibility requirements.

## Boundaries proved by the model

- **Article 82**: incorporate public venue construction into development and territorial plans ∧ no alteration without legal procedure ∧ solicit sports department opinions in design and completion acceptance ∧ meet national accessibility environment requirements ∧ effectively satisfy accessibility needs of the elderly, persons with disabilities and other specific groups.

## Examples and boundaries

- Five-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“No alteration without legal procedures”**: scope of alteration procedures.
2. **“National accessibility environment requirements”**: applicable version of standards.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 82 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.PublicVenuesPlanningAccessibility` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.PublicVenuesPlanningAccessibility.lean --check-downstream` generated 22 candidates (22 valid, 0 invalid), killed 22/22 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
