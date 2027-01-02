# Vocational training, employment guidance and student support: Community Corrections Law Art. 37

[中文](../../../topics/procedural/community-corrections-employment-support.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/EmploymentSupport.lean) · [Mapping](../../mapping/procedural/community-corrections-employment-support.md)

Article 37 of the Community Corrections Law provides: 社区矫正机构可以协调有关部门和单位，依法对就业困难的社区矫正对象开展职业技能培训、就业指导，帮助社区矫正对象中的在校学生完成学业。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “relevant departments and units”, “employment difficulty”, “vocational skills training and employment guidance”, “student among the subjects” and “completing studies”.

## Boundaries proved by the model

- **Article 37 (employment support)**: coordinates departments/units ∧ employment difficulty ∧ vocational training ∧ employment guidance.
- **Article 37 (student support)**: student among subjects ∧ helps complete studies.

## Examples and boundaries

- Four-way and two-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Employment difficulty”**: assessment.
2. **“Vocational skills training and employment guidance”**: forms.
3. **“Student among the subjects”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 37 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.EmploymentSupport` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.EmploymentSupport.lean --check-downstream` generated 20 candidates (20 valid, 0 invalid), killed 20/20 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
