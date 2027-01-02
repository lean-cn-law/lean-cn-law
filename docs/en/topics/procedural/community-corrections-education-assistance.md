# Assistance in education by guardians, family, workplace or school: Community Corrections Law Art. 39

[中文](../../../topics/procedural/community-corrections-education-assistance.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/EducationAssistance.lean) · [Mapping](../../mapping/procedural/community-corrections-education-assistance.md)

Article 39 of the Community Corrections Law provides: 社区矫正对象的监护人、家庭成员，所在单位或者就读学校应当协助社区矫正机构做好对社区矫正对象的教育。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “guardian, family member, workplace or school”, “assistance” and “education of the subject”.

## Boundaries proved by the model

- **Article 39**: guardian, family member, workplace or school ∧ assists institution ∧ does education of subject.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Assistance”**: methods and scope.
2. **“School”**: identification.
3. **“Education of the subject”**: content.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 39 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.EducationAssistance` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.EducationAssistance.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
