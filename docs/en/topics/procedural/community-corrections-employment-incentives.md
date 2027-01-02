# Jobs, vocational training and preferential policies: Community Corrections Law Art. 41

[中文](../../../topics/procedural/community-corrections-employment-incentives.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/EmploymentIncentives.lean) · [Mapping](../../mapping/procedural/community-corrections-employment-incentives.md)

Article 41 of the Community Corrections Law provides: 国家鼓励企业事业单位、社会组织为社区矫正对象提供就业岗位和职业技能培训。招用符合条件的社区矫正对象的企业，按照规定享受国家优惠政策。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “enterprises, public institutions and social organizations”, “jobs and vocational training”, “eligible subjects”, “according to rules” and “State preferential policies”.

## Boundaries proved by the model

- **Article 41 sentence 1**: State encourages employers ∧ provides jobs and vocational training.
- **Article 41 sentence 2**: enterprise recruits eligible subject ∧ enjoys preferential policy under rules.

## Examples and boundaries

- Two-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Eligible community correction subject”**: conditions.
2. **“State preferential policies”**: scope.
3. **“According to rules”**: basis.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 41 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.EmploymentIncentives` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.EmploymentIncentives.lean --check-downstream` generated 12 candidates (12 valid, 0 invalid), killed 12/12 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
