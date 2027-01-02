# Student physique health examination, monitoring and evaluation: Sports Law Art. 30

[中文](../../../topics/administrative/sports-physique-health-monitoring.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/StudentPhysiqueHealthMonitoring.lean) · [Mapping](../../mapping/administrative/sports-physique-health-monitoring.md)

Article 30 of the Sports Law provides: 学校应当建立学生体质健康检查制度。教育、体育和卫生健康行政部门应当加强对学生体质的监测和评估。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of examination system content and monitoring/evaluation.

## Boundaries proved by the model

- **Article 30**: schools establish student physique health examination system ∧ education, sports and health administrative departments strengthen monitoring and evaluation of student physique.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Student physique health examination system”**: examination cycle and record management.
2. **“Monitoring and evaluation”**: division of duties among the three departments.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 30 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.StudentPhysiqueHealthMonitoring` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.StudentPhysiqueHealthMonitoring.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
