# Academic level examination of the sports subject: Sports Law Art. 29

[中文](../../../topics/administrative/sports-subject-examination.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Sports/SportsSubjectExamination.lean) · [Mapping](../../mapping/administrative/sports-subject-examination.md)

Article 29 of the Sports Law provides: 国家将体育科目纳入初中、高中学业水平考试范围，建立符合学科特点的考核机制。病残等特殊体质学生的体育科目考核，应当充分考虑其身体状况。

## Sources and scope

- The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).
- Distinct from the existing `Sports` modules; no duplication.
- Not covered: specific assessment of examination scope, assessment mechanism and consideration of special physique students.

## Boundaries proved by the model

- **Article 29**: include sports subject in junior/senior high academic level examinations ∧ establish assessment mechanism fitting subject characteristics ∧ fully consider physical condition of students with special physique such as sick or disabled.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Assessment mechanism suited to subject characteristics”**: content and evaluation standards.
2. **“Fully consider their physical condition”**: determination and procedure.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 29 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.Sports.SportsSubjectExamination` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsSubjectExamination.lean --check-downstream` generated 12 candidates (12 valid, 0 invalid), killed 12/12 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
