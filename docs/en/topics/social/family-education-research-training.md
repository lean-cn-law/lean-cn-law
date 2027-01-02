# Family education research and professional training: Family Education Promotion Law Art. 11

[中文](../../../topics/social/family-education-research-training.md) · [Lean model](../../../../CnLaw/Semantics/Social/FamilyEducation/FamilyEducationResearchAndTraining.lean) · [Mapping](../../mapping/social/family-education-research-training.md)

Article 11 of the Family Education Promotion Law provides: 国家鼓励开展家庭教育研究，鼓励高等学校开设家庭教育专业课程，支持师范院校和有条件的高等学校加强家庭教育学科建设，培养家庭教育服务专业人才，开展家庭教育服务人员培训。

## Sources and scope

- The Family Education Promotion Law of the PRC (`cn_06_028`, adopted 2021-10-23, effective 2022-01-01).
- Distinct from the existing `FamilyEducation` modules; no duplication.
- Not covered: specific assessment of research encouragement, university courses, discipline construction, talent cultivation and personnel training.

## Boundaries proved by the model

- **Article 11**: encourages family education research ∧ encourages higher education institutions to offer family education courses ∧ supports strengthening discipline construction ∧ cultivates family education service professionals ∧ conducts training for service personnel.

## Examples and boundaries

- Five-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Family education professional courses”**: curriculum standards.
2. **“Training for family education service personnel”**: training bodies and qualifications.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 11 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Social.FamilyEducation.FamilyEducationResearchAndTraining` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Social.FamilyEducation.FamilyEducationResearchAndTraining.lean --check-downstream` generated 18 candidates (18 valid, 0 invalid), killed 18/18 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
