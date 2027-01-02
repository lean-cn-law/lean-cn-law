# Youth sports activities and health prevention: Sports Law Art. 36

[中文](../../../topics/administrative/sports-youth-health-prevention.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/YouthHealthPrevention.lean) · [Mapping](../../mapping/administrative/sports-youth-health-prevention.md)

Article 36 of the Sports Law provides: 教育行政部门、体育行政部门和学校应当组织、引导青少年参加体育活动，预防和控制青少年近视、肥胖等不良健康状况，家庭应当予以配合。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of organizing/guiding, health prevention and family cooperation.

## Boundaries proved by the model

- **Article 36**: education and sports departments and schools organize and guide youth to participate in sports activities ∧ prevent and control myopia, obesity and other adverse health conditions ∧ families cooperate.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“And other adverse health conditions”**: scope.
2. **“Families shall cooperate”**: manifestations of the cooperation duty.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 36 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.YouthHealthPrevention` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.YouthHealthPrevention.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
