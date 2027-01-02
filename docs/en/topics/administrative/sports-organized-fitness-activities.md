# State organs, enterprises and mass organizations organizing national fitness activities: Sports Law Art. 21

[中文](../../../topics/administrative/sports-organized-fitness-activities.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/OrganizedFitnessActivities.lean) · [Mapping](../../mapping/administrative/sports-organized-fitness-activities.md)

Article 21 of the Sports Law provides: 国家机关、企业事业单位和工会、共产主义青年团、妇女联合会、残疾人联合会等群团组织应当根据各自特点，组织开展日常体育锻炼和各级各类体育运动会等全民健身活动。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of subject scope, characteristics and activity forms.

## Boundaries proved by the model

- **Article 21**: designated unit or mass organization ∧ according to own characteristics ∧ organize daily exercise, sports meets at all levels and other national fitness activities.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“And other mass organizations”**: scope of the open list.
2. **“According to own characteristics”**: organization methods and frequency.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 21 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.OrganizedFitnessActivities` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.OrganizedFitnessActivities.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
