# School sports evaluation and sports administrative department support: Sports Law Art. 25

[中文](../../../topics/administrative/sports-school-evaluation-support.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SchoolSportsEvaluationAndSupport.lean) · [Mapping](../../mapping/administrative/sports-school-evaluation-support.md)

Article 25 of the Sports Law provides: 教育行政部门和学校应当将体育纳入学生综合素质评价范围，将达到国家学生体质健康标准要求作为教育教学考核的重要内容，培养学生体育锻炼习惯，提升学生体育素养。体育行政部门应当在传授体育知识技能、组织体育训练、举办体育赛事活动、管理体育场地设施等方面为学校提供指导和帮助，并配合教育行政部门推进学校运动队和高水平运动队建设。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of comprehensive quality evaluation, physique health standards, guidance/help and team building.

## Boundaries proved by the model

- **Article 25**: include sports in comprehensive quality evaluation ∧ treat physique health standards as key assessment content ∧ cultivate exercise habits ∧ enhance sports literacy ∧ sports administrative departments provide guidance and help ∧ cooperate to promote team building.

## Examples and boundaries

- Six-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“National student physique health standards”**: version and enforcement body.
2. **“School teams and high-level teams”**: identification and building subjects.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 25 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SchoolSportsEvaluationAndSupport` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SchoolSportsEvaluationAndSupport.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
